module

public import StarHeight.EpisodeEndpoint
public import StarHeight.EpisodeLocal
public import StarHeight.EpisodeClockVelocity

/-! Finite choices of standard phases, offsets and clock adjustments. -/

@[expose] public section

open OAI.GeneralizedStarHeight
open scoped BigOperators Classical

namespace StarHeight.Params

/-- If the sum of the individual exclusion bounds is smaller than the menu,
one choice avoids all the excluded tests. -/
theorem exists_avoiding_finset {A D : Type*} [Fintype A]
    (tests : Finset D) (bad : D → A → Prop) (K : ℕ)
    (hbad : ∀ t ∈ tests, ((Finset.univ : Finset A).filter (bad t)).card ≤ K)
    (hsize : tests.card * K < Fintype.card A) :
    ∃ a : A, ∀ t ∈ tests, ¬ bad t a := by
  classical
  let omitted := tests.biUnion (fun t => (Finset.univ : Finset A).filter (bad t))
  have hc : omitted.card ≤ tests.card * K := by
    calc
      omitted.card ≤ ∑ t ∈ tests, ((Finset.univ : Finset A).filter (bad t)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ tests, K := Finset.sum_le_sum hbad
      _ = tests.card * K := by simp
  have hproper : omitted ≠ Finset.univ := by
    intro he
    rw [he, Finset.card_univ] at hc
    omega
  obtain ⟨a, -, ha⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ _, hproper⟩)
  refine ⟨a, ?_⟩
  intro t ht hb
  exact ha (Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩)

/-- The rule's possible rejection offsets can be made numerous, in prescribed
residue classes, and separated from one another. -/
structure PhaseOffsets (Be copies trials : ℕ) (h₀ : ℤ) where
  trial : Fin trials → ℤ
  offset : Fin Be × Fin copies → ℤ
  trial_pos : ∀ t, 0 < trial t
  trial_separated : ∀ i j, i ≠ j → 2 * h₀ < |trial i - trial j|
  offset_mod : ∀ i, offset i % Be = (i.1.val : ℤ)
  offset_gt_trial : ∀ i j, trial j < offset i
  offset_separated : ∀ i j t u, i ≠ j →
    2 * h₀ + |trial t - trial u| < |offset i - offset j|

private theorem int_abs_mul_gap {n : ℤ} (hn : 0 ≤ n) {x y : ℤ} (hne : x ≠ y) :
    n ≤ |n * x - n * y| := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hn]
  apply le_mul_of_one_le_right hn
  have h : |x - y| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
  have ha := abs_nonneg (x - y)
  omega

theorem exists_phaseOffsets (Be copies trials : ℕ) (hBe : 0 < Be) (h₀ : ℤ) (hh : 0 ≤ h₀) :
    Nonempty (PhaseOffsets Be copies trials h₀) := by
  let step := 2 * h₀ + 1
  let bound := step * (trials : ℤ)
  let gap := 2 * h₀ + 2 * bound + (Be : ℤ) + 2
  let t (i : Fin trials) : ℤ := step * ((i.val : ℤ) + 1)
  let iden (i : Fin Be × Fin copies) : ℕ := i.1.val * copies + i.2.val
  let f (i : Fin Be × Fin copies) : ℤ := (Be : ℤ) * (gap * ((iden i : ℤ) + 1)) + i.1.val
  have hstep : 0 < step := by dsimp [step]; omega
  have hbound : 0 ≤ bound := mul_nonneg hstep.le (by positivity)
  have hgap : 0 < gap := by dsimp [gap]; omega
  have ht₀ (i : Fin trials) : 0 < t i := mul_pos hstep (by positivity)
  have ht₁ (i : Fin trials) : t i ≤ bound :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_of_lt i.isLt) hstep.le
  have hid : Function.Injective iden := by
    intro i j he
    have hc : 0 < copies := Nat.zero_lt_of_lt i.2.isLt
    have hs : iden i % copies = i.2.val := by
      simp [iden, Nat.mul_comm i.1.val copies, Nat.mod_eq_of_lt i.2.isLt]
    have ht : iden j % copies = j.2.val := by
      simp [iden, Nat.mul_comm j.1.val copies, Nat.mod_eq_of_lt j.2.isLt]
    have hij := hs.symm.trans ((congrArg (· % copies) he).trans ht)
    refine Prod.ext (Fin.ext ?_) (Fin.ext hij)
    have hm : i.1.val * copies = j.1.val * copies := by
      dsimp [iden] at he
      omega
    exact Nat.eq_of_mul_eq_mul_right hc hm
  refine ⟨⟨t, f, ht₀, ?_, ?_, ?_, ?_⟩⟩
  · intro i j h
    have hne : (i.val : ℤ) + 1 ≠ (j.val : ℤ) + 1 := by
      intro h'
      apply h
      apply Fin.ext
      exact_mod_cast (add_right_cancel h')
    exact lt_of_lt_of_le (by dsimp [step]; omega) (int_abs_mul_gap hstep.le hne)
  · intro i
    dsimp [f]
    rw [Int.add_emod, Int.mul_emod_right, zero_add, Int.emod_emod]
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.1.isLt)
  · intro i j
    have hbase : gap ≤ gap * ((iden i : ℤ) + 1) :=
      le_mul_of_one_le_right hgap.le (by omega)
    have hB : (1 : ℤ) ≤ Be := by exact_mod_cast hBe
    have hg' : gap * ((iden i : ℤ) + 1) ≤ Be * (gap * ((iden i : ℤ) + 1)) := by
      exact le_mul_of_one_le_left (hgap.le.trans hbase) hB
    have hi : 0 ≤ (i.1.val : ℤ) := by positivity
    have h21 : bound < gap := by dsimp [gap]; omega
    exact (ht₁ j).trans_lt (h21.trans_le (hbase.trans
      (hg'.trans (le_add_of_nonneg_right hi))))
  · intro i j x y hij
    have hne : ((iden i : ℤ) + 1) ≠ ((iden j : ℤ) + 1) := by
      intro e
      apply hij
      apply hid
      exact_mod_cast (add_right_cancel e)
    have hA := int_abs_mul_gap (mul_nonneg (show 0 ≤ (Be : ℤ) by positivity) hgap.le) hne
    have hB : (1 : ℤ) ≤ Be := by exact_mod_cast hBe
    have hfactor : gap ≤ (Be : ℤ) * gap := le_mul_of_one_le_left hgap.le hB
    have he : |(i.1.val : ℤ) - (j.1.val : ℤ)| < (Be : ℤ) := by
      have hi : (i.1.val : ℤ) < (Be : ℤ) := by exact_mod_cast i.1.isLt
      have hj : (j.1.val : ℤ) < (Be : ℤ) := by exact_mod_cast j.1.isLt
      have hzi : (0 : ℤ) ≤ i.1.val := by positivity
      have hzj : (0 : ℤ) ≤ j.1.val := by positivity
      exact abs_lt.mpr ⟨by omega, by omega⟩
    have hto : |t x - t y| ≤ bound := abs_le.mpr ⟨by
      have := ht₀ x; have := ht₁ y; omega, by
      have := ht₀ y; have := ht₁ x; omega⟩
    let g (i : Fin Be × Fin copies) := (Be : ℤ) * gap * ((iden i : ℤ) + 1)
    have ht' : |g i - g j| ≤ |f i - f j| + |(i.1.val : ℤ) - j.1.val| := by
      have h := abs_sub_le (g i - g j) (f i - f j) 0
      have e : g i - g j - (f i - f j) = -(i.1.val - (j.1.val : ℤ)) := by dsimp [f, g]; ring
      simpa only [e, abs_neg, sub_zero, add_comm] using h
    change (Be : ℤ) * gap ≤ |g i - g j| at hA
    have hgap_eq : gap = 2 * h₀ + 2 * bound + (Be : ℤ) + 2 := rfl
    omega

/-- Pick a trial shift avoiding all the residues of an early offset plus the
difference of two phase offsets. -/
theorem exists_trial_avoid {D T : Type*} [Fintype D] [Fintype T] (P : Finset ℤ)
    (r : T → ℤ) (s : D → ℤ) (p : ℤ) (hr : Function.Injective (fun i => r i % p))
    (hsize : P.card * Fintype.card D ^ 2 < Fintype.card T) :
    ∃ i : T, ∀ a ∈ P, ∀ j k : D, r i % p ≠ (a + s j - s k) % p := by
  classical
  let bad := (Finset.univ : Finset (↥P × D × D)).image
    (fun x => ((x.1.val : ℤ) + s x.2.1 - s x.2.2) % p)
  have hc : bad.card ≤ P.card * Fintype.card D ^ 2 := by
    have hh := Finset.card_image_le (s := (Finset.univ : Finset (↥P × D × D)))
      (f := fun x => ((x.1.val : ℤ) + s x.2.1 - s x.2.2) % p)
    simpa [bad, pow_two, mul_assoc] using hh
  let rs := (Finset.univ : Finset T).image (fun i => r i % p)
  have hrs : rs.card = Fintype.card T := by simp [rs, Finset.card_image_of_injective _ hr]
  have hn : ¬ rs ⊆ bad := by
    intro he
    have := Finset.card_le_card he
    omega
  obtain ⟨x, hx, he⟩ := Finset.not_subset.mp hn
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨i, ?_⟩
  intro a ha j k e
  exact he (Finset.mem_image.mpr ⟨(⟨a, ha⟩, j, k), Finset.mem_univ _, e.symm⟩)

end StarHeight.Params
