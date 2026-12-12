module

public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

namespace StarHeight

/-- If all the numbers through `n` divide entries of a finite set, the
least common multiple through `n` divides the product of those entries. -/
theorem lcmUpto_dvd_product {s : Finset ℕ} {n : ℕ}
    (h : ∀ u, 0 < u → u ≤ n → ∃ q ∈ s, u ∣ q) :
    Nat.lcmUpto n ∣ ∏ q ∈ s, q := by
  rw [Nat.lcmUpto]
  apply Finset.lcm_dvd
  intro u hu
  obtain ⟨q, hq, hd⟩ := h u (by have := (Finset.mem_Icc.mp hu).1; omega) (Finset.mem_Icc.mp hu).2
  exact hd.trans (Finset.dvd_prod_of_mem _ hq)

private theorem linear_lt_pow (k : ℕ) : 2 * k + 5 < 2 ^ (k + 4) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : k.succ + 4 = (k + 4) + 1 := by omega
    rw [h, pow_succ]
    omega

/-- An integer of logarithmic size that divides none of the given positive entries. -/
theorem exists_missing_divisor (s : Finset ℕ) (hs : ∀ q ∈ s, 0 < q)
    (k : ℕ) (hprod : (∏ q ∈ s, q) ≤ 2 ^ k) :
    ∃ u, 0 < u ∧ u ≤ 2 * k + 4 ∧ ∀ q ∈ s, ¬ u ∣ q := by
  classical
  by_contra! h
  let n := 2 * k + 4
  have hd : Nat.lcmUpto n ∣ ∏ q ∈ s, q := lcmUpto_dvd_product (fun u hu hle => h u hu hle)
  have hpos : 0 < ∏ q ∈ s, q := Finset.prod_pos hs
  have hlcm : Nat.lcmUpto n ≤ 2 ^ k := (Nat.le_of_dvd hpos hd).trans hprod
  have hpow : 2 ^ n ≤ (n + 1) * 2 ^ k :=
    (Chebyshev.two_pow_le_mul_lcmUpto n).trans (Nat.mul_le_mul_left _ hlcm)
  have hle : (n + 1) * 2 ^ k < 2 ^ n := by
    calc
      _ < 2 ^ (k + 4) * 2 ^ k := Nat.mul_lt_mul_of_pos_right (linear_lt_pow k) (by positivity)
      _ = 2 ^ n := by rw [← pow_add]; congr 1; dsimp [n]; omega
  exact (not_lt_of_ge hpow) hle

theorem exists_bounded_group_length (s : Finset ℕ) (hs : ∀ q ∈ s, 0 < q)
    (k : ℕ) (hprod : (∏ q ∈ s, q) ≤ 2 ^ k) {m : ℕ} (hm : 0 < m) :
    ∃ ℓ, 0 < ℓ ∧ m ∣ ℓ ∧ ℓ ≤ m * (2 * k + 4) ∧ ∀ q ∈ s, ¬ ℓ ∣ q := by
  obtain ⟨u, hu, hbound, h⟩ := exists_missing_divisor s hs k hprod
  exact ⟨m * u, Nat.mul_pos hm hu, dvd_mul_right _ _, Nat.mul_le_mul_left _ hbound,
    fun q hq he => h q hq ((dvd_mul_left _ _).trans he)⟩

end StarHeight
