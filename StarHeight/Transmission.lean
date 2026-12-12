module

public import StarHeight.Recovery
public import StarHeight.Returns

/-! Section 11. Compile transmissions to a single shared star.
A join carries the outgoing state, record and any checks imposed on the next
sender. End-of-word tests have their own receiving language. -/

@[expose] public section
open scoped Computability
open OAI.GeneralizedStarHeight EpisodeAlgebra

namespace StarHeight
variable {α U J : Type*}

structure Transmission (α U J : Type*) where
  start : U → J
  send : J → Language α
  receive : J → Language α
  finish : U → Language α
  padding : Language α
  bound : ℕ
  send_size : ∀ a, ∀ w ∈ send a, w.length ≤ bound
  receive_size : ∀ a, ∀ w ∈ receive a, w.length ≤ bound
  finish_size : ∀ y, ∀ w ∈ finish y, w.length ≤ bound
  pad_size : ∀ w ∈ padding, w.length ≤ bound
  positive : ∀ a, [] ∉ send a

namespace Transmission
variable (C : Transmission α U J)

def ordinary : Language α := ⨆ j, C.receive j * C.send j

def factors : Language α := C.padding + C.ordinary

def language (j : J) (y : U) := C.send j * C.factors∗ * C.finish y

def last (j : J) (y : U) := C.send j * C.padding∗ * C.finish y

def step (j k : J) := C.send j * C.padding∗ * C.receive k

theorem finite_factors [Finite α] : FinLang C.factors := by
  apply (List.finite_length_le α (C.bound+C.bound)).subset
  intro w h
  change w.length ≤ _
  rcases (Language.mem_add _ _ _).mp h with h|h
  · exact (C.pad_size w h).trans (Nat.le_add_right _ _)
  · obtain ⟨j,_,hp,_,hq,rfl⟩ := Language.mem_iSup.mp h
    exact List.length_append ▸ Nat.add_le_add (C.receive_size j _ hp) (C.send_size j _ hq)

theorem step_pos {j k : J} {w : List α} (h : w ∈ C.step j k) : 0 < w.length := by
  obtain ⟨_,⟨a,ha,_,_,rfl⟩,_,_,rfl⟩ := h
  have := List.length_pos_of_ne_nil (fun h => C.positive _ (h ▸ ha) : a ≠ [])
  simp only [List.length_append]
  omega

theorem has_sender {j : J} {y : U} {w : List α} (h : w ∈ C.language j y) :
    ∃ p ∈ C.send j, p <+: w := by
  obtain ⟨_,⟨a,ha,b,_,rfl⟩,c,_,rfl⟩ := h
  exact ⟨a,ha,b++c,(List.append_assoc _ _ _).symm⟩

theorem unroll (j : J) (y : U) :
    C.language j y = C.last j y + ⨆ k, C.step j k * C.language k y := by
  have he : C.factors∗ = C.padding∗ + C.padding∗ * C.ordinary * C.factors∗ := by
    have h := star_union C.padding C.ordinary
    change C.factors∗ = _ at h
    rw [h]
    conv_lhs => rw [← Language.one_add_self_mul_kstar_eq_kstar (C.padding∗ * C.ordinary),
      add_mul,one_mul,mul_assoc (C.padding∗ * C.ordinary)]
  unfold language last step
  conv_lhs => rw [he]
  simp only [ordinary,mul_add,add_mul,Language.mul_iSup,Language.iSup_mul,mul_assoc]

/-- The invariant refers to the remaining physical suffix of one fixed word.
An interior receiver may rely on the bounded evidence of the following sender. -/
structure Invariant (ok chosen : J → List α → Prop) (out : U) : Prop where
  terminal : ∀ j w y, ok j w → w ∈ C.last j y → y = out
  advance : ∀ j k u v, ok j (u ++ v) → u ∈ C.step j k →
    (∃ p ∈ C.send k, p <+: v) → ok k v
  cover : ∀ j w, chosen j w → w ∈ C.last j out ∨
    ∃ k u v, w = u ++ v ∧ u ∈ C.step j k ∧ chosen k v

theorem correct {ok chosen : J → List α → Prop} {out : U} (h : C.Invariant ok chosen out)
    (j : J) (w : List α) (hj : ok j w) (hc : chosen j w) (y : U) :
    w ∈ C.language j y ↔ out = y := by
  constructor
  · clear hc
    induction hw : w.length using Nat.strong_induction_on generalizing j w with
    | h n ih =>
      subst n
      rw [C.unroll,Language.mem_add,Language.mem_iSup]
      rintro (he | ⟨k,u,hu,v,hv,rfl⟩)
      · exact (h.terminal j w y hj he).symm
      · have := C.step_pos hu
        exact ih v.length (by simp [this]) k v (h.advance _ _ _ _ hj hu (C.has_sender hv)) rfl hv
  · rintro rfl
    clear hj
    induction hw : w.length using Nat.strong_induction_on generalizing j w with
    | h n ih =>
      subst n
      rw [C.unroll,Language.mem_add,Language.mem_iSup]
      rcases h.cover j w hc with he|⟨k,u,v,rfl,hu,hv⟩
      · exact Or.inl he
      · have := C.step_pos hu
        exact Or.inr ⟨k,Language.append_mem_mul hu (ih v.length (by simp [this]) k v hv rfl)⟩

/-- Assemble a verified system. The sole shift may use the whole input word. -/
def inner [Finite α] {S : Type*} [AddCommGroup U] {D : Language α}
    {G : List α → S → S} (embed : S → U) (hi : Function.Injective embed)
    (act : List α → U → U) (hz : ∀ e ∈ D, act e 0 = 0)
    (hl : ∀ e ∈ D, ∀ x, act e (embed x) = embed (G e x))
    (shift : List α → U)
    (entry : ∀ es, AllIn D es → es.flatten ≠ [] → ∀ x, ∃ ok chosen : J → List α → Prop,
      ok (C.start x) es.flatten ∧ chosen (C.start x) es.flatten ∧ C.Invariant ok chosen (updateWord act x es + shift es.flatten)) :
    InnerData D C.factors G U where
  embed := embed
  injective := hi
  step := act
  zero := hz
  lift := hl
  shift := shift
  P := C.send ∘ C.start
  Q := C.finish
  finP x := (List.finite_length_le α C.bound).subset (C.send_size (C.start x))
  finQ y := (List.finite_length_le α C.bound).subset (C.finish_size y)
  positivePair x _ hx := (C.positive _ hx).elim
  correct es hs hn x y := by
    obtain ⟨_,_,h0,hc,h⟩ := entry es hs hn x
    exact C.correct h _ _ h0 hc y

end Transmission
end StarHeight
