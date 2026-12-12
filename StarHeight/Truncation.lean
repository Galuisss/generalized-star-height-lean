module

public import StarHeight.Assembly

/-! Restrict both splits to episodes from a finite subcode. -/

@[expose] public section

open scoped Computability
open OAI.GeneralizedStarHeight EpisodeAlgebra AffineRecovery RightRegular

namespace StarHeight
variable {α M S U : Type*} {E D : Language α}

structure Cut (E D : Language α) (G : List α → S → S) where
  P : S → Language α
  Q : S → Language α
  sound : SplitSound E G P Q
  available : SplitAvailable E D G P Q

def short (n : ℕ) : Language α := {w | w.length ≤ n}

theorem short_finite [Finite α] (n : ℕ) {L : Language α} : FinLang (L ⊓ short n) :=
  (List.finite_length_le α n).subset fun _ h => h.2

namespace Cut

variable {G : List α → S → S} (c : Cut E D G)

def trim (n : ℕ) : Cut (E ⊓ short n) (D ⊓ short n) G where
  P x := c.P x ⊓ short n
  Q y := c.Q y ⊓ short n
  sound := fun x y es u v he hu hv => c.sound x y es u v (he.mono inf_le_left) hu.1 hv.1
  available := by
    intro e he hn x
    obtain ⟨u,hu,v,hv,rfl⟩ := Language.mem_mul.mp (c.available e he.1 (fun hd => hn ⟨hd,he.2⟩) x)
    have hl : (u ++ v).length ≤ n := he.2
    rw [List.length_append] at hl
    exact Language.mem_mul.mpr ⟨u,⟨hu,(Nat.le_add_right _ _).trans hl⟩,v,
      ⟨hv,(Nat.le_add_left _ _).trans hl⟩,rfl⟩

variable (d : Cut D 0 G)

theorem no_empty (x y : S) : [] ∈ d.P x → [] ∉ d.Q y := by
  intro hx hy
  obtain ⟨_,_,he,_⟩ := d.sound x y [] [] [] (by simp [AllIn]) hx hy List.prefix_rfl
  contradiction

def skipFree (n : ℕ) : Cut (D ⊓ short n) 0 G where
  P := (d.trim n).P
  Q := (d.trim n).Q
  sound := (d.trim n).sound
  available := fun e he _ => (d.trim n).available e he (fun h => h.1)

noncomputable def factors (d : Cut D 0 G) : Language α := ⨆ j, d.Q j * d.P j

theorem finite_factors [Finite S] (hp : ∀ x, FinLang (d.P x)) (hq : ∀ y, FinLang (d.Q y)) :
    FinLang d.factors := by
  apply (Set.finite_iUnion fun j => (hq j).mul (hp j)).subset
  intro w hw
  exact Set.mem_iUnion.mpr (Language.mem_iSup.mp hw)

theorem split_no_skip [DecidableEq S] (hc : PrefixCode D) (x y : S) :
    graph D G x y = D∗ ⊓ ((if x = y then 1 else 0) + d.P x * d.factors∗ * d.Q y) := by
  rw [split_identity (D' := 0) hc le_rfl bot_le G d.P d.Q d.sound d.available]
  have simplify (i : S) (f : S → Language α) :
      (⨆ j, if i = j then f j else 0) = f i := by
    apply le_antisymm
    · apply iSup_le
      intro j
      split
      · subst j; exact le_rfl
      · exact bot_le
    · exact le_iSup_of_le i (by simp)
  have hstart : start (graph 0 G) d.P x = d.P x := by simp [start,graph_empty,ite_mul,simplify]
  have hfinish : finish (graph 0 G) d.Q y = d.Q y := by simp [finish,graph_empty,mul_ite,eq_comm (b := y),simplify]
  have hmid : middle (graph 0 G) d.P d.Q = d.factors := by
    simp [middle,graph_empty,factors,mul_ite,ite_mul,simplify]
  rw [body,hstart,hfinish,hmid,graph_empty]

end Cut

variable [AddCommGroup U] {G : List α → S → S}

noncomputable def cutToInner (hc : PrefixCode D) (L : List α → U →+ U) (b : List α → U)
    (ι : S → U) (hi : Function.Injective ι) (hl : ∀ e ∈ D, ∀ x, L e (ι x) = ι (G e x))
    (d : Cut D 0 (affine L b)) (hp : ∀ x, FinLang (d.P x)) (hq : ∀ y, FinLang (d.Q y)) :
    InnerData D d.factors G U := by
  classical
  let parse (w : List α) := if h : w ∈ D∗ then (Language.mem_kstar.mp h).choose else []
  refine ⟨ι,hi,fun w => L w,fun _ _ => map_zero _,hl,
    fun w => updateWord (affine L b) 0 (parse w),d.P,d.Q,hp,hq,d.no_empty,?_⟩
  intro es he hn x y
  have hw : es.flatten ∈ D∗ := Language.join_mem_kstar he
  have hparse : parse es.flatten = es := by
    rw [show parse es.flatten = (Language.mem_kstar.mp hw).choose from dite_eq_left hw]
    obtain ⟨hh,hall⟩ := (Language.mem_kstar.mp hw).choose_spec
    exact flatten_injective hc hall he hh.symm
  rw [hparse,← update_eq_linear_add,← graph_iff_update hc le_rfl (affine L b) x y he,
    d.split_no_skip hc]
  have hempty : es.flatten ∉ (if x = y then 1 else 0 : Language α) := by
    split <;> simp [hn]
  simp only [Language.mem_inf,Language.mem_add,hw,hempty,true_and,false_or]

variable [Monoid M] [Fintype M] (T : FreeMonoid α →* M)

/-- Two consecutive exact cuts with arbitrary codeword lengths, as in the bound-three proof. -/
structure DoubleSplit (E : Language α) where
  code : PrefixCode E
  D : Language α
  sub : D ≤ E
  shift : List α → V M
  outer : Cut E D (affine (linear T) shift)
  L : List α → (V M × ZMod 2) →+ (V M × ZMod 2)
  b : List α → V M × ZMod 2
  lift : ∀ e ∈ D, ∀ x, L e (x,1) = (affine (linear T) shift e x,1)
  inner : Cut D 0 (affine L b)

variable {T}

noncomputable def DoubleSplit.trim [Finite α] (c : DoubleSplit T E) (n : ℕ) :
    Splitting T (E ⊓ short n) := by
  classical
  have hd : PrefixCode (c.D ⊓ short n) :=
    ⟨fun h => c.code.1 (c.sub h.1),
      fun u hu v hv => c.code.2 u (c.sub hu.1) v (c.sub hv.1)⟩
  let d := c.inner.skipFree n
  have hp (x) : FinLang (d.P x) := short_finite n
  have hq (x) : FinLang (d.Q x) := short_finite n
  exact ⟨⟨fun h => c.code.1 h.1, fun hu hv => c.code.2 _ hu.1 _ hv.1⟩,
    short_finite n,_,inf_le_inf_right _ c.sub,c.shift,(c.outer.trim n).P,(c.outer.trim n).Q,
    (fun _ => short_finite n),(fun _ => short_finite n),(c.outer.trim n).sound,
    (c.outer.trim n).available,d.factors,d.finite_factors hp hq,
    cutToInner hd c.L c.b (fun x => (x,1)) (fun _ _ h => congrArg Prod.fst h)
      (fun e h => c.lift e h.1) d hp hq⟩

end StarHeight
