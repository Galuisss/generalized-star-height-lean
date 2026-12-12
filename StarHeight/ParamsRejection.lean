module

public import StarHeight.ParamsPhases
public import OAI.Computability.StarHeight.MarkerSearch

/-! Spacing the translated marker tests and choosing their preliminary scale. -/

@[expose] public section

open OAI.GeneralizedStarHeight
open scoped BigOperators Classical

namespace StarHeight.Params

namespace PhaseOffsets

variable {Be copies trials : ℕ} {h₀ : ℤ}

noncomputable def size (V : PhaseOffsets Be copies trials h₀) : ℤ :=
  ∑ i : Fin Be × Fin copies, |V.offset i|

theorem le_size (V : PhaseOffsets Be copies trials h₀) (i : Fin Be × Fin copies) :
    V.offset i ≤ V.size := by
  apply (le_abs_self _).trans
  exact Finset.single_le_sum (f := fun i => |V.offset i|)
    (fun j _ => abs_nonneg (V.offset j)) (Finset.mem_univ i)

theorem size_nonneg (V : PhaseOffsets Be copies trials h₀) : 0 ≤ V.size :=
  Finset.sum_nonneg fun i _ => abs_nonneg (V.offset i)

noncomputable def initialSpacing (V : PhaseOffsets Be copies trials h₀) : ℕ :=
  (V.size + 3 * h₀ + 2).toNat

theorem initialSpacing_ge (V : PhaseOffsets Be copies trials h₀) (hh : 0 ≤ h₀) :
    V.size + 3 * h₀ + 2 = (V.initialSpacing : ℤ) := by
  exact (Int.toNat_of_nonneg (by linarith [V.size_nonneg])).symm

theorem offset_lt_spacing (V : PhaseOffsets Be copies trials h₀) (hh : 0 ≤ h₀)
    (i : Fin Be × Fin copies) : V.offset i + 3 * h₀ < (V.initialSpacing : ℤ) := by
  linarith [V.initialSpacing_ge hh, V.le_size i]

theorem trial_lt_spacing (V : PhaseOffsets Be copies trials h₀) (hh : 0 ≤ h₀)
    (i : Fin Be × Fin copies) (j : Fin trials) : V.trial j < (V.initialSpacing : ℤ) := by
  exact (V.offset_gt_trial i j).trans (by linarith [V.offset_lt_spacing hh i])

def testOffset (V : PhaseOffsets Be copies trials h₀)
    (i : (Fin Be × Fin copies) × Fin trials) : ℤ :=
  V.offset i.1 - V.trial i.2

theorem testOffset_pos (V : PhaseOffsets Be copies trials h₀)
    (i : (Fin Be × Fin copies) × Fin trials) : 0 < V.testOffset i :=
  sub_pos.mpr (V.offset_gt_trial i.1 i.2)

theorem testOffset_le_size (V : PhaseOffsets Be copies trials h₀)
    (i : (Fin Be × Fin copies) × Fin trials) : V.testOffset i ≤ V.size := by
  exact (sub_le_self _ (V.trial_pos i.2).le).trans (V.le_size i.1)

theorem testOffset_separation (V : PhaseOffsets Be copies trials h₀) (hh : 0 ≤ h₀)
    (i j : (Fin Be × Fin copies) × Fin trials) (h : i ≠ j) :
    h₀ < |V.testOffset i - V.testOffset j| := by
  by_cases hi : i.1 = j.1
  · have hj : i.2 ≠ j.2 := fun hj => h (Prod.ext hi hj)
    have hk := V.trial_separated i.2 j.2 hj
    have e : V.testOffset i - V.testOffset j = -(V.trial i.2 - V.trial j.2) := by
      unfold testOffset
      rw [hi]
      ring
    rw [e, abs_neg]
    omega
  · have ho := V.offset_separated i.1 j.1 i.2 j.2 hi
    have htri := abs_sub_le (V.offset i.1 - V.offset j.1) (V.trial i.2 - V.trial j.2) 0
    have e : V.testOffset i - V.testOffset j =
        V.offset i.1 - V.offset j.1 - (V.trial i.2 - V.trial j.2) := by
      unfold testOffset
      ring
    rw [← e, sub_zero, sub_zero] at htri
    omega

/-- On any one compact early interval the one-sided tests reject at most one offset. -/
theorem card_rejected (V : PhaseOffsets Be copies trials h₀) (hh : 0 ≤ h₀)
    (S : Set ℤ) (hS : MarkerSearch.Separated S (V.initialSpacing : ℤ))
    (early : Finset ℤ) (origin : ℤ)
    (hspan : ∀ x ∈ early, ∀ y ∈ early, |x - y| ≤ h₀) :
    (early.filter (fun x => ∃ i, origin + x + V.testOffset i ∈ S)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxP, i, hi⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyP, j, hj⟩ := Finset.mem_filter.mp hy
  have hI : 0 < V.testOffset i := V.testOffset_pos i
  have hJ : 0 < V.testOffset j := V.testOffset_pos j
  have hIS := V.testOffset_le_size i
  have hJS := V.testOffset_le_size j
  have hXY := hspan x hxP y hyP
  have hd : |origin + x + V.testOffset i - (origin + y + V.testOffset j)| < (V.initialSpacing : ℤ) := by
    rw [show origin + x + V.testOffset i - (origin + y + V.testOffset j) =
      (x - y) + (V.testOffset i - V.testOffset j) by ring]
    have he : |V.testOffset i - V.testOffset j| ≤ V.size := abs_le.mpr ⟨by omega, by omega⟩
    exact (abs_add_le _ _).trans_lt (by linarith [V.initialSpacing_ge hh])
  have he : origin + x + V.testOffset i = origin + y + V.testOffset j :=
    Classical.byContradiction (fun h => (not_le_of_gt hd) (hS _ hi _ hj h))
  have hij : i = j := by
    by_contra hn
    have hfar := V.testOffset_separation hh i j hn
    have hzero : V.testOffset i - V.testOffset j = -(x - y) := by omega
    rw [hzero, abs_neg] at hfar
    omega
  rw [hij] at he
  omega

end PhaseOffsets

/-- Bounds for the preliminary finite lists before any searches or clock are
chosen. -/
theorem exists_phase_menus (Be : ℕ) (hBe : 0 < Be) (h₀ : ℤ) (hh : 0 ≤ h₀)
    (early : Finset ℤ) (K : ℕ) :
    ∃ copies trials d₀ : ℕ,
      early.card * (Be * copies) ^ 2 < trials ∧
      (early.card ^ 4 + early.card ^ 3) * K < copies ∧
      2 ≤ d₀ ∧ ∃ M : PhaseOffsets Be copies trials h₀,
        M.initialSpacing = d₀ ∧
        (∀ i, M.offset i + 3 * h₀ < (d₀ : ℤ)) ∧
        (∀ t, M.trial t < (d₀ : ℤ)) := by
  let copies := (early.card ^ 4 + early.card ^ 3) * K + 1
  let trials := early.card * (Be * copies) ^ 2 + 1
  obtain ⟨M⟩ := exists_phaseOffsets Be copies trials hBe h₀ hh
  have hM := M.initialSpacing_ge hh
  have hn := M.size_nonneg
  refine ⟨copies, trials, M.initialSpacing, Nat.lt_succ_self _, Nat.lt_succ_self _, by omega,
    M, rfl, M.offset_lt_spacing hh, ?_⟩
  intro t
  exact M.trial_lt_spacing hh (⟨0, hBe⟩, ⟨0, Nat.zero_lt_succ _⟩) t

end StarHeight.Params
