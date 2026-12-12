module

public import StarHeight.Counts
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SemidirectProduct

/-! A direct proof of the scattered-subword criterion for finite nilpotent groups.
For a p-group G a left difference of functions G → 𝔽ₚ is a commutator in the
finite p-group 𝔽ₚ[G] ⋊ G. Iterating differences therefore terminates. -/

@[expose] public section

namespace StarHeight.Nilpotent
open SemidirectProduct
open scoped commutatorElement

variable {A G : Type*} [Group G] {p : ℕ}

def diff (g : G) (f : G → ZMod p) (x : G) := f (g * x) - f x

private def translate (p : ℕ) (G : Type*) [Group G] :
    G →* MulAut (Multiplicative (G → ZMod p)) where
  toFun g := AddEquiv.toMultiplicative {
    toFun := fun f x => f (g⁻¹ * x)
    invFun := fun f x => f (g * x)
    left_inv := fun f => by funext x; simp
    right_inv := fun f => by funext x; simp
    map_add' := fun _ _ => rfl }
  map_one' := by
    apply MulEquiv.ext
    intro v
    apply Multiplicative.toAdd.injective
    change (fun x => v.toAdd ((1 : G)⁻¹ * x)) = v.toAdd
    simp
  map_mul' := by
    intro x y
    apply MulEquiv.ext
    intro v
    apply Multiplicative.toAdd.injective
    change (fun g => v.toAdd ((x*y)⁻¹ * g)) = (fun g => v.toAdd (y⁻¹ * (x⁻¹ * g)))
    simp [mul_assoc]

private abbrev Wreath (p : ℕ) (G : Type*) [Group G] :=
  Multiplicative (G → ZMod p) ⋊[translate p G] G

private def store (f : G → ZMod p) : Wreath p G := inl (Multiplicative.ofAdd f)

private theorem store_diff (g : G) (f : G → ZMod p) :
    store (diff g f) = ⁅(inr g⁻¹ : Wreath p G), store f⁆ := by
  have he : Multiplicative.ofAdd (diff g f) =
      translate p G g⁻¹ (Multiplicative.ofAdd f) * (Multiplicative.ofAdd f)⁻¹ := by
    apply Multiplicative.toAdd.injective
    change diff g f = (fun x => f (g⁻¹⁻¹ * x)) + -f
    funext x
    simp [diff,sub_eq_add_neg]
  unfold store
  rw [he,map_mul,inl_aut,commutatorElement_def]
  simp only [map_inv]

private theorem finite_wreath [Finite G] [Fact p.Prime] (hg : IsPGroup p G) :
    ∃ n, (⊤ : Subgroup (Wreath p G)).lowerCentralSeries n = ⊥ := by
  have : Finite (Wreath p G) := Finite.of_equiv _ equivProd.symm
  have hw : IsPGroup p (Wreath p G) := by
    obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp hg
    apply IsPGroup.of_card (n := Nat.card G + n)
    rw [SemidirectProduct.card,← Nat.card_congr Multiplicative.ofAdd,Nat.card_fun,
      Nat.card_zmod, pow_add, ← hn]
  exact Subgroup.nilpotent_iff_lowerCentralSeries.mp hw.isNilpotent

variable [DecidableEq A]

/-- Finite linear combinations of scattered-subword counts, including the empty pattern. -/
inductive CountLinear (p : ℕ) : (List A → ZMod p) → Prop
  | term (a : ZMod p) (v : List A) : CountLinear p (fun w => a * (subsequenceCount v w : ZMod p))
  | add {f g} : CountLinear p f → CountLinear p g → CountLinear p (fun w => f w + g w)

theorem CountLinear.const (a : ZMod p) : CountLinear p (fun _ : List A => a) := by
  simpa [subsequenceCount] using (CountLinear.term a ([] : List A))

private def collect (a : A) (f : List A → ZMod p) : List A → ZMod p
  | [] => 0
  | b :: w => collect a f w + if a = b then f w else 0

private theorem CountLinear.collect {f : List A → ZMod p} (h : CountLinear p f) (a : A) :
    CountLinear p (Nilpotent.collect a f) := by
  induction h with
  | term b v =>
    convert CountLinear.term b (a :: v) using 1
    funext w
    induction w with
    | nil => simp [Nilpotent.collect,subsequenceCount]
    | cons c w ih =>
      rw [Nilpotent.collect,ih]
      by_cases ha : a = c <;> simp [ha,subsequenceCount,subsequenceCountBy_cons,mul_add]
  | @add f g _ _ ih ik =>
    convert ih.add ik using 1
    funext w
    induction w with
    | nil => simp [Nilpotent.collect]
    | cons b w ih =>
      rw [Nilpotent.collect, ih, Nilpotent.collect, Nilpotent.collect]
      split <;> abel

private theorem CountLinear.sum {ι : Type*} (s : Finset ι) (f : ι → List A → ZMod p)
    (h : ∀ i, CountLinear p (f i)) : CountLinear p (fun w => ∑ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (CountLinear.const (A := A) (0 : ZMod p))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

private theorem telescope [Fintype A] (σ : A → G) (f : G → ZMod p) (w : List A) :
    f (w.map σ).prod = f 1 +
      ∑ a : A, collect a (fun u => diff (σ a) f (u.map σ).prod) w := by
  induction w with
  | nil => simp [collect]
  | cons b w ih =>
    simp only [List.map_cons,List.prod_cons,collect,Finset.sum_add_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,← add_assoc,← ih]
    unfold diff
    abel

/-- Every prime-field-valued observable of a product in a finite p-group is a
finite linear combination of subsequence counts. -/
theorem countLinear_of_pGroup [Finite A] [Finite G] [Fact p.Prime] (hg : IsPGroup p G)
    (σ : A → G) (f : G → ZMod p) :
    CountLinear p (fun w => f (w.map σ).prod) := by
  let _ := Fintype.ofFinite A
  let C := (⊤ : Subgroup (Wreath p G)).lowerCentralSeries
  obtain ⟨n,hn⟩ := finite_wreath hg
  suffices ∀ (i k : ℕ), k + i = n → ∀ f : G → ZMod p, store f ∈ C k →
      CountLinear p (fun w => f (w.map σ).prod) from
    this n 0 (zero_add n) f (Subgroup.mem_top _)
  intro i
  induction i with
  | zero =>
    intro k hk f hf
    change store f ∈ (⊤ : Subgroup (Wreath p G)).lowerCentralSeries k at hf
    rw [Nat.add_zero] at hk
    rw [hk,hn,Subgroup.mem_bot] at hf
    have hz : f = 0 := congrArg (fun t : Wreath p G => t.left.toAdd) hf
    subst f
    exact .const 0
  | succ i ih =>
    intro k hk f hf
    simp_rw [telescope σ f]
    apply (CountLinear.const (f 1)).add
    apply CountLinear.sum
    intro a
    apply CountLinear.collect
    apply ih (k+1) (by omega)
    rw [store_diff]
    change _ ∈ ⁅C k, (⊤ : Subgroup (Wreath p G))⁆
    rw [Subgroup.commutator_comm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hf

end StarHeight.Nilpotent
