module

public import StarHeight.ParamsNets
public import StarHeight.EpisodeLocal

/-! Concrete search windows and the progressions used by each role. -/

@[expose] public section

open OAI.GeneralizedStarHeight
open scoped Classical

namespace StarHeight.Params

/-- An ordinary or an additional search, before placing its center. -/
structure SearchSizes where
  B : ℕ
  B_pos : 0 < B
  H : ℤ
  H_nonneg : 0 ≤ H
  span : ℤ
  span_nonneg : 0 ≤ span
  preliminary : ℕ

namespace SearchSizes

variable (C : SearchSizes)

def leftStep : ℤ := (C.B : ℤ) * (2 * (C.H + C.span) + 3)

def left (u : ℤ) : ℤ := C.leftStep * u

def leftMax : ℤ := C.left ((C.B : ℤ) - 1)

def spacing : ℕ :=
  (10 * (C.leftMax + C.H + C.span + C.preliminary + 1) + 1).toNat

def rightStep (extension : ℤ) : ℤ :=
  2 * C.B * (2 * (C.H + max C.span extension) + 3)

def rightBase : ℤ := 2 * C.B * (C.leftMax + 2 * C.spacing + 1)

def right (extension u : ℤ) : ℤ := C.rightBase + C.rightStep extension * u

theorem leftStep_pos : 0 < C.leftStep := by
  have := C.H_nonneg
  have := C.span_nonneg
  have hB : (0 : ℤ) < C.B := by exact_mod_cast C.B_pos
  unfold leftStep
  exact mul_pos hB (by omega)

theorem left_nonneg {u : ℤ} (hu : 0 ≤ u) : 0 ≤ C.left u :=
  mul_nonneg C.leftStep_pos.le hu

theorem left_le_max {u : ℤ} (hu : u < (C.B : ℤ)) : C.left u ≤ C.leftMax :=
  mul_le_mul_of_nonneg_left (by omega) C.leftStep_pos.le

theorem leftMax_nonneg : 0 ≤ C.leftMax := by
  apply C.left_nonneg
  have : (0 : ℤ) < C.B := by exact_mod_cast C.B_pos
  omega

theorem spacing_eq :
    (C.spacing : ℤ) = 10 * (C.leftMax + C.H + C.span + C.preliminary + 1) + 1 := by
  have := C.leftMax_nonneg
  have := C.H_nonneg
  have := C.span_nonneg
  unfold spacing
  exact Int.toNat_of_nonneg (by positivity)

theorem spacing_ge : 2 ≤ C.spacing := by
  have := C.spacing_eq
  have := C.leftMax_nonneg
  have := C.H_nonneg
  have := C.span_nonneg
  omega

theorem rightStep_pos (extension : ℤ) : 0 < C.rightStep extension := by
  have hb : (0 : ℤ) < C.B := by exact_mod_cast C.B_pos
  unfold rightStep
  apply mul_pos (by positivity)
  have := C.H_nonneg
  have := C.span_nonneg
  have := le_max_left C.span extension
  omega

theorem right_ge_base (extension : ℤ) {u : ℤ} (hu : 0 ≤ u) :
    C.rightBase ≤ C.right extension u :=
  le_add_of_nonneg_right (mul_nonneg (C.rightStep_pos _).le hu)

theorem right_le_max (extension : ℤ) {u : ℤ} (hu : u < (C.B : ℤ)) :
    C.right extension u ≤ C.right extension ((C.B : ℤ) - 1) :=
  add_le_add_right (mul_le_mul_of_nonneg_left (by omega) (C.rightStep_pos _).le) C.rightBase

theorem right_base_large : C.leftMax + 2 * C.spacing < C.rightBase := by
  have hB : (1 : ℤ) ≤ C.B := by exact_mod_cast Nat.succ_le_of_lt C.B_pos
  have hn := C.leftMax_nonneg
  have hmult : 1 ≤ (2 : ℤ) * C.B := by omega
  have h := le_mul_of_one_le_left (show 0 ≤ C.leftMax + 2 * C.spacing + 1 by positivity) hmult
  unfold rightBase
  omega

theorem right_dvd (extension u : ℤ) : (2 * (C.B : ℤ)) ∣ C.right extension u := by
  unfold right rightBase rightStep
  exact dvd_add (dvd_mul_right _ _) ((dvd_mul_right _ _).trans (dvd_mul_right _ _))

theorem left_dvd (u : ℤ) : (C.B : ℤ) ∣ C.left u := by
  unfold left leftStep
  exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)

def window (markers : Set ℤ) (center extension : ℤ) : EpisodeLocal.Window :=
  ⟨markers, center, C.left, C.right extension, C.span, extension⟩

private theorem abs_gap {z x y : ℤ} (hz : 0 ≤ z) (hne : x ≠ y) :
    z ≤ |z * x - z * y| := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hz]
  have hne0 : |x - y| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
  have hn := abs_nonneg (x - y)
  exact le_mul_of_one_le_right hz (by omega)

set_option maxHeartbeats 400000 in
theorem window_spacing {markers : Set ℤ} (center extension : ℤ)
    (h : MarkerSearch.Separated markers (C.spacing : ℤ)) :
    (C.window markers center extension).Spacing C.B C.H := by
  refine ⟨C.span_nonneg, ?_⟩
  refine ⟨C.spacing, C.leftMax, h, ?_, ?_, ?_, ?_⟩
  · change 2 * (C.H + C.leftMax) + 2 * C.span < (C.spacing : ℤ)
    have := C.leftMax_nonneg
    have := C.H_nonneg
    have := C.span_nonneg
    have := C.spacing_eq
    omega
  · intro u hu hu'
    change 0 ≤ C.left u ∧ C.left u ≤ C.leftMax
    exact ⟨C.left_nonneg hu, C.left_le_max hu'⟩
  · intro u v hu hu' hv hv' hne
    change 2 * (C.H + C.span) < |C.leftStep * u - C.leftStep * v|
    have hb : (1 : ℤ) ≤ C.B := by exact_mod_cast Nat.succ_le_of_lt C.B_pos
    have hge : 2 * (C.H + C.span) + 3 ≤ C.leftStep :=
      le_mul_of_one_le_left (by linarith [C.H_nonneg, C.span_nonneg]) hb
    exact (show 2 * (C.H + C.span) < C.leftStep by omega).trans_le
      (abs_gap C.leftStep_pos.le hne)
  · intro u v hu hu' hv hv' hne
    change 2 * (C.H + max extension C.span) < |C.rightBase + C.rightStep extension * u -
      (C.rightBase + C.rightStep extension * v)|
    rw [add_sub_add_left_eq_sub, max_comm extension C.span]
    have hb : (1 : ℤ) ≤ 2 * C.B := by
      have : (1 : ℤ) ≤ C.B := by exact_mod_cast Nat.succ_le_of_lt C.B_pos
      omega
    have hc : 0 ≤ 2 * (C.H + max C.span extension) + 3 := by
      linarith [C.H_nonneg, C.span_nonneg, le_max_left C.span extension]
    have hge : 2 * (C.H + max C.span extension) + 3 ≤ C.rightStep extension :=
      le_mul_of_one_le_left hc hb
    exact (show 2 * (C.H + max C.span extension) < C.rightStep extension by omega).trans_le
      (abs_gap (C.rightStep_pos _).le hne)

end SearchSizes

/-- A progression after a search window contains all the required periodic
subprogressions, while fitting inside the extension. -/
structure PeriodicRoleSizes where
  B : ℕ
  periodLimit : ℕ
  factorial : ℕ
  mesh : ℕ
  monoidCard : ℕ
  radius : ℤ
  B_pos : 0 < B
  radius_nonneg : 0 ≤ radius
  mesh_pos : 0 < mesh
  factorial_pos : 0 < factorial

namespace PeriodicRoleSizes

variable (C : PeriodicRoleSizes)

def padding : ℤ := (C.B : ℤ) * (C.radius + (C.monoidCard + 2) * C.periodLimit + 1)

def span : ℤ := (C.B : ℤ) * (C.periodLimit * C.factorial * C.mesh : ℕ)

def extension : ℤ := C.padding + C.span + 2 * C.periodLimit + 1

noncomputable def offsets (right : ℤ) : Finset ℤ :=
  progressionOffsets (right + C.padding) C.B (C.periodLimit * C.factorial * C.mesh)

noncomputable def periodOffsets (right : ℤ) (p : ℕ) : Finset ℤ :=
  progressionOffsets (right + C.padding) (p * C.factorial * C.B : ℕ) C.mesh

theorem padding_ge : C.radius + (C.monoidCard + 2) * C.periodLimit + 1 ≤ C.padding := by
  unfold padding
  exact le_mul_of_one_le_left (by have := C.radius_nonneg; positivity)
    (by exact_mod_cast Nat.succ_le_of_lt C.B_pos)

theorem padding_dvd : (C.B : ℤ) ∣ C.padding :=
  dvd_mul_right _ _

theorem periodOffsets_subset (right : ℤ) {p : ℕ} (hp : p < C.periodLimit) :
    C.periodOffsets right p ⊆ C.offsets right := by
  intro x hx
  obtain ⟨i, hi, h⟩ := progressionOffsets_mem.mp hx
  have hl : i * (p * C.factorial) < C.periodLimit * C.factorial * C.mesh := by
    have h₁ : p * C.factorial < C.periodLimit * C.factorial :=
      Nat.mul_lt_mul_of_pos_right hp C.factorial_pos
    have h₂ : i * (p * C.factorial) < C.mesh * (C.periodLimit * C.factorial) :=
      Nat.mul_lt_mul_of_lt_of_le hi h₁.le (Nat.mul_pos (Nat.zero_lt_of_lt hp) C.factorial_pos)
    simpa only [Nat.mul_comm C.mesh] using h₂
  refine progressionOffsets_mem.mpr ⟨i * (p * C.factorial), hl, ?_⟩
  rw [h]
  push_cast
  ring

theorem offsets_bounds {right x : ℤ} (h : x ∈ C.offsets right) :
    right + C.padding ≤ x ∧ x ≤ right + C.padding + C.span := by
  have := progressionOffsets_bounds (show (0 : ℤ) ≤ C.B by positivity) h
  simpa [span, mul_comm (C.B : ℤ)] using this

theorem offsets_dvd {right : ℤ} (h : (C.B : ℤ) ∣ right) (x : ℤ) (hx : x ∈ C.offsets right) :
    (C.B : ℤ) ∣ x :=
  progressionOffsets_dvd (dvd_add h C.padding_dvd) (dvd_refl _) x hx

theorem offsets_diameter {right x y : ℤ} (hx : x ∈ C.offsets right) (hy : y ∈ C.offsets right) :
    |x - y| ≤ C.span := by
  have h₁ := C.offsets_bounds hx
  have h₂ := C.offsets_bounds hy
  exact abs_le.mpr ⟨by omega, by omega⟩

theorem periodOffsets_net {D : Type*} [Fintype D] (v : D → ℝ) {ρ : ℝ} (right : ℤ) (p : ℕ)
    (h : ClockNet v (progressionOffsets 0 (p * C.factorial * C.B : ℕ) C.mesh) ρ) :
    ClockNet v (C.periodOffsets right p) ρ :=
  h.progression_translate _

end PeriodicRoleSizes

end StarHeight.Params
