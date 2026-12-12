module

public import StarHeight.ParamsLengths
public import StarHeight.EpisodeClockRational

/-! The finite integer lists supplied to the sparse clock. -/

@[expose] public section

open OAI.GeneralizedStarHeight
open scoped Classical BigOperators

namespace StarHeight.Params

variable {I : Type*} [Fintype I]

/-- Use both the undisplaced and displaced version of each deep position. -/
def positionVariant (t δ : I → ℤ) (i : I) (variant : Bool) : ℤ :=
  t i + if variant then δ i else 0

noncomputable def earlyClockList (P : Finset ℤ) (K : ℕ) : Finset ℤ :=
  (P.product (Finset.range (K + 1))).image (fun p => p.1 + (p.2 : ℤ))

noncomputable def deepClockList (t δ : I → ℤ) (K : ℕ) : Finset ℤ :=
  ((Finset.univ : Finset (I × Bool)).product (Finset.range (K + 1))).image
    (fun p => positionVariant t δ p.1.1 p.1.2 + (p.2 : ℤ))

noncomputable def differenceClockList (t δ : I → ℤ) (K : ℕ) : Finset ℤ :=
  ((Finset.univ : Finset (I × I × Bool × Fin (K + 1))).filter (fun p => p.1 ≠ p.2.1)).image
    (fun p => positionVariant t δ p.1 p.2.2.1 - t p.2.1 + (p.2.2.2.val : ℤ))

noncomputable def beforeEarlyClockList (P : Finset ℤ) (t δ : I → ℤ) : Finset ℤ :=
  ((Finset.univ : Finset (I × Bool)).product P).image
    (fun p => positionVariant t δ p.1.1 p.1.2 - p.2)

noncomputable def afterEarlyClockList (P : Finset ℤ) (t : I → ℤ) (K : ℕ) : Finset ℤ :=
  ((P.product (Finset.univ : Finset I)).product (Finset.range (K + 1))).image
    (fun p => p.1.1 - t p.1.2 + (p.2 : ℤ))

noncomputable def clockTranslations (P : Finset ℤ) (t δ : I → ℤ) (K : ℕ) (H : ℤ) : Finset ℤ :=
  let s := earlyClockList P K ∪ deepClockList t δ K ∪ differenceClockList t δ K ∪
    beforeEarlyClockList P t δ ∪ afterEarlyClockList P t K
  Finset.Icc (-H) H ∪ s ∪ s.image (fun u => -u)

noncomputable def clockAvoided (P : Finset ℤ) (t δ : I → ℤ) (head K : ℕ) : Finset ℤ :=
  earlyClockList P (head + K) ∪ deepClockList t δ (head + K)

theorem early_mem_clockList {P : Finset ℤ} {p : ℤ} (hp : p ∈ P) {K b : ℕ} (hb : b ≤ K) :
    p + b ∈ earlyClockList P K :=
  Finset.mem_image.mpr ⟨(p, b), Finset.mem_product.mpr ⟨hp, Finset.mem_range.mpr (by omega)⟩, rfl⟩

theorem deep_mem_clockList (t δ : I → ℤ) (i : I) (a : Bool) {K b : ℕ} (hb : b ≤ K) :
    positionVariant t δ i a + b ∈ deepClockList t δ K :=
  Finset.mem_image.mpr ⟨((i, a), b),
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (by omega)⟩, rfl⟩

theorem difference_mem_clockList (t δ : I → ℤ) {i j : I} (hij : i ≠ j)
    (a : Bool) {K b : ℕ} (hb : b ≤ K) :
    positionVariant t δ i a - t j + b ∈ differenceClockList t δ K :=
  Finset.mem_image.mpr ⟨(i, j, a, ⟨b, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩

theorem clockAvoided_positive {P : Finset ℤ} {t δ : I → ℤ} {head K : ℕ}
    (hP : ∀ p ∈ P, 0 < p) (ht : ∀ i a, 0 < positionVariant t δ i a) :
    ∀ u ∈ clockAvoided P t δ head K, 0 < u := by
  intro u hu
  rcases Finset.mem_union.mp hu with h | h
  · obtain ⟨⟨p, b⟩, hp, rfl⟩ := Finset.mem_image.mp h
    exact add_pos_of_pos_of_nonneg (hP p (Finset.mem_product.mp hp).1) (by positivity)
  · obtain ⟨⟨⟨i, a⟩, b⟩, _, rfl⟩ := Finset.mem_image.mp h
    exact add_pos_of_pos_of_nonneg (ht i a) (by positivity)

/-- After separating the powers of three, bounded jitter cannot create a
collision between two different ordered pairs. -/
theorem ordered_pair_of_equal_with_jitter {i j i' j' : ℕ} (hij : i ≠ j) (hij' : i' ≠ j')
    (G u v : ℤ) (hu : |u - v| < G)
    (e : G * ((3 : ℤ) ^ i - 3 ^ j) + u = G * ((3 : ℤ) ^ i' - 3 ^ j') + v) :
    i = i' ∧ j = j' := by
  have hdiv : G ∣ u - v := by
    refine ⟨((3 : ℤ) ^ i' - 3 ^ j') - (3 ^ i - 3 ^ j), ?_⟩
    linear_combination e
  have h := Int.eq_zero_of_abs_lt_dvd hdiv hu
  have hG : 0 < G := (abs_nonneg _).trans_lt hu
  have hpow : (3 : ℤ) ^ i - 3 ^ j = 3 ^ i' - 3 ^ j' := by
    have e' : G * ((3 : ℤ) ^ i - 3 ^ j - (3 ^ i' - 3 ^ j')) = 0 := by
      linear_combination e - h
    exact sub_eq_zero.mp ((mul_eq_zero.mp e').resolve_left hG.ne')
  exact powThree_difference_inj hij hij' hpow

/-- The ordinary translate bound specializes to the preliminary and deep lists. -/
theorem clockTranslations_early_deep (P : Finset ℤ) (t δ : I → ℤ) (K : ℕ) (H : ℤ) :
    earlyClockList P K ∪ deepClockList t δ K ⊆ clockTranslations P t δ K H := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ h)))))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ h)))))

end StarHeight.Params
