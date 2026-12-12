module

public import StarHeight.NormalForm
public import OAI.Computability.StarHeight.Recognition

/-! Recovery of a skipped computation and the outer split in Proposition 2.1. -/

@[expose] public section

open scoped Computability
open OAI.GeneralizedStarHeight EpisodeAlgebra

namespace StarHeight
variable {α S U : Type*} {E D F : Language α} {G : List α → S → S}

/-- The intermediate translation is allowed to depend on the entire word.
The codeword updates need only agree with the lifted action on embedded states and zero. -/
structure InnerData (D F : Language α) (G : List α → S → S)
    (U : Type*) [AddCommGroup U] where
  embed : S → U
  injective : Function.Injective embed
  step : List α → U → U
  zero : ∀ e ∈ D, step e 0 = 0
  lift : ∀ e ∈ D, ∀ x, step e (embed x) = embed (G e x)
  shift : List α → U
  P : U → Language α
  Q : U → Language α
  finP : ∀ x, FinLang (P x)
  finQ : ∀ y, FinLang (Q y)
  positivePair : ∀ x y, [] ∈ P x → [] ∉ Q y
  correct : ∀ es, AllIn D es → es.flatten ≠ [] → ∀ x y,
    es.flatten ∈ P x * F∗ * Q y ↔ updateWord step x es + shift es.flatten = y

namespace InnerData

variable [AddCommGroup U] (I : InnerData D F G U)

private theorem update_zero {es : List (List α)} (h : AllIn D es) :
    updateWord I.step 0 es = 0 := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    rw [updateWord_cons, I.zero a (h a (by simp))]
    exact ih fun b hb => h b (by simp [hb])

private theorem positive (x y : U) : [] ∉ I.P x * F∗ * I.Q y := by
  rintro ⟨_,⟨p,hp,_,_,rfl⟩,_,hq,he⟩
  obtain ⟨hpair, rfl⟩ := List.append_eq_nil_iff.mp he
  exact I.positivePair x y ((List.append_eq_nil_iff.mp hpair).1 ▸ hp) hq

theorem formula (hD : IsPrefixCode D) (x y : S) :
    graph D G x y = graph 0 G x y +
    ⨆ b : U, D∗ ⊓ (I.P (I.embed x) * F∗ * I.Q (I.embed y + b)) ⊓ (I.P 0 * F∗ * I.Q b) := by
  ext w
  rw [Language.mem_add, Language.mem_iSup]
  constructor
  · rintro ⟨es,he,rfl,hxy⟩
    by_cases h : es.flatten = []
    · have hh : es = [] := flatten_injective hD.toOAI he
        (show AllIn D [] by simp [AllIn]) h
      subst es
      exact .inl ⟨[],by simp [AllIn],rfl,hxy⟩
    right
    refine ⟨I.shift es.flatten,⟨Language.join_mem_kstar he,(I.correct es he h _ _).mpr ?_⟩,
      (I.correct es he h _ _).mpr ?_⟩
    · rw [updateWord_embed I.embed I.lift he x, hxy]
    · rw [I.update_zero he, zero_add]
  · rintro (h | ⟨b,⟨hw,hx⟩,hz⟩)
    · exact graph_mono bot_le G x y h
    obtain ⟨es,rfl,he⟩ := Language.mem_kstar.mp hw
    have hn : es.flatten ≠ [] := fun h => I.positive 0 b (h ▸ hz)
    have hb := (I.correct es he hn 0 b).mp hz
    rw [I.update_zero he, zero_add] at hb
    have hxy := (I.correct es he hn _ _).mp hx
    rw [updateWord_embed I.embed I.lift he x, hb] at hxy
    exact ⟨es,he,rfl,I.injective (add_right_cancel hxy)⟩

include I in
theorem graph_test [Finite U] (hD : IsPrefixCode D) (x y : S) :
    Test D F (graph D G x y) := by
  classical
  rw [I.formula hD x y, graph_empty]
  refine .add (.finite ?_) (.iSup fun b => ?_)
  · split
    · exact fin_one
    · exact fin_zero
  · have h := Test.term (D := D) (F := F) [] [] (I.finP (I.embed x)) (I.finQ (I.embed y + b))
      (I.finP 0) (I.finQ b)
    change Test D F (1 * _ * 1) at h
    rwa [one_mul,mul_one] at h

end InnerData

theorem Test.form (h : Test D F E) (hd : FinLang D) (hf : FinLang F) : SharedForm E := by
  induction h with
  | finite h => exact .finite h
  | term u v hA hB hA' hB' =>
    have hs : ∀ {X Y : Language α}, FinLang X → FinLang Y → SharedForm (X * F∗ * Y) :=
      fun hX hY => .mul (.mul (.finite hX) (.star (.finite hf))) (.finite hY)
    exact .mul (.mul (.finite (fin_singleton u))
      (.inf (.inf (.star (.finite hd)) (hs hA hB)) (hs hA' hB'))) (.finite (fin_singleton v))
  | add _ _ h k => exact .add h k

/-- One application of the outer split. The only nontrivial outer star has a shared base. -/
theorem outer_split [Finite S] (hE : IsPrefixCode E) (he : FinLang E)
    (hDE : D ≤ E) (hf : FinLang F)
    (P Q : S → Language α) (hp : ∀ x, FinLang (P x)) (hq : ∀ y, FinLang (Q y))
    (hs : SplitSound E G P Q) (ha : SplitAvailable E D G P Q)
    (hw : ∀ x y, Test D F (graph D G x y)) (x y : S) :
    SharedForm (graph E G x y) := by
  have hd : FinLang D := Set.Finite.subset he hDE
  have hc : IsPrefixCode D := ⟨fun h => hE.nonempty (hDE h),
    fun hu hv => hE.prefix_free (hDE hu) (hDE hv)⟩
  have ht (i j) := (hw i j).form hd hf
  rw [split_identity hE.toOAI le_rfl hDE G P Q hs ha]
  have hmid : SharedBase (middle (graph D G) P Q) :=
    ⟨D,F,hd,hc,hf,.iSup fun j => .iSup fun i => (hw j i).context (hq j) (hp i)⟩
  exact .inf (.star (.finite he)) (.add (ht x y)
    (.mul (.mul (.iSup fun i => .mul (ht x i) (.finite (hp i))) (.star hmid))
      (.iSup fun j => .mul (.finite (hq j)) (ht j y))))

end StarHeight
