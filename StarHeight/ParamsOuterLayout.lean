module

public import StarHeight.ParamsWindows
public import StarHeight.ParamsMarkers
public import StarHeight.ParamsStages
public import StarHeight.EpisodeOuterSources

/-! Place the reference windows, ordinary searches and their cut roles. -/

@[expose] public section

open OAI.GeneralizedStarHeight
open StarHeight.EpisodeOuter
open scoped Classical

namespace StarHeight.Params

/-- The outer search widths are fixed in order of the three provisional meshes. -/
structure OuterScales where
  B : ℕ
  B_pos : 0 < B
  H : ℤ
  H_nonneg : 0 ≤ H
  preliminary : ℕ
  monoidCard : ℕ
  meshMain : ℕ
  meshOrdinary : ℕ
  meshExtra : ℕ
  main_pos : 0 < meshMain
  ordinary_pos : 0 < meshOrdinary
  extra_pos : 0 < meshExtra

namespace OuterScales

variable (C : OuterScales) (α : Type*) [Fintype α]

def mainSpan : ℤ := (C.B : ℤ) * C.meshMain

def ordinary : SearchSizes := ⟨C.B, C.B_pos, C.H, C.H_nonneg, C.mainSpan, by unfold mainSpan; positivity,
  C.preliminary⟩

def dA : ℕ := C.ordinary.spacing + 1

def ordinarySeed : ℕ := 3 * C.ordinary.spacing ^ 2 + 1

noncomputable def ordinaryRule : LocalMarkers.Rule α C.ordinary.spacing C.ordinarySeed :=
  preliminaryRule _ _ C.ordinary.spacing_ge (Nat.lt_succ_self _)

def leftRole : PeriodicRoleSizes :=
  ⟨C.B, C.dA, C.monoidCard.factorial, C.meshOrdinary, C.monoidCard, 0, C.B_pos,
    le_rfl, C.ordinary_pos, Nat.factorial_pos _⟩

noncomputable def ordinaryRole : PeriodicRoleSizes :=
  ⟨C.B, C.ordinary.spacing, C.monoidCard.factorial, C.meshOrdinary, C.monoidCard,
    (C.ordinaryRule α).r, C.B_pos, (Int.natCast_nonneg _).trans (C.ordinaryRule α).radius_ge,
    C.ordinary_pos, Nat.factorial_pos _⟩

def leftSeed : ℕ :=
  3 * C.dA ^ 2 + (C.leftRole.padding + C.leftRole.span).toNat + 1

noncomputable def leftRule : LocalMarkers.Rule α C.dA C.leftSeed :=
  preliminaryRule _ _ (by have := C.ordinary.spacing_ge; unfold dA; omega)
    (by unfold leftSeed; omega)

noncomputable def rightSpan : ℤ :=
  max C.mainSpan (max C.leftRole.span (C.ordinaryRole α).span)

noncomputable def rightSlope : ℤ := 2 * (C.H + C.rightSpan α) + 3

theorem rightSpan_nonneg : 0 ≤ C.rightSpan α := by
  apply le_trans _ (le_max_left _ _)
  unfold mainSpan
  positivity

noncomputable def extra : SearchSizes :=
  ⟨C.B, C.B_pos, C.H, C.H_nonneg, C.mainSpan, by unfold mainSpan; positivity,
    ((C.B : ℤ) * C.rightSlope α + C.rightSpan α + C.dA + C.preliminary + 1).toNat⟩

noncomputable def extraSeed : ℕ := 3 * (C.extra α).spacing ^ 2 + 1

noncomputable def extraRule : LocalMarkers.Rule α (C.extra α).spacing (C.extraSeed α) :=
  preliminaryRule _ _ (C.extra α).spacing_ge (Nat.lt_succ_self _)

noncomputable def extraRole : PeriodicRoleSizes :=
  ⟨C.B, (C.extra α).spacing, C.monoidCard.factorial, C.meshExtra, C.monoidCard,
    (C.extraRule α).r, C.B_pos, (Int.natCast_nonneg _).trans (C.extraRule α).radius_ge,
    C.extra_pos, Nat.factorial_pos _⟩

theorem rightBounds :
    2 * C.H + ((C.B : ℤ) - 1) * C.rightSlope α + 2 * C.rightSpan α < ((C.extra α).spacing : ℤ) := by
  have hH := C.H_nonneg
  have hW := C.rightSpan_nonneg α
  have hLeft := (C.extra α).leftMax_nonneg
  have hS : 0 ≤ C.rightSlope α := by unfold rightSlope; omega
  have hpre : ((C.extra α).preliminary : ℤ) =
      (C.B : ℤ) * C.rightSlope α + C.rightSpan α + C.dA + C.preliminary + 1 :=
    Int.toNat_of_nonneg (by positivity)
  have hSpan := (C.extra α).span_nonneg
  have hsp := (C.extra α).spacing_eq
  have heH : (C.extra α).H = C.H := rfl
  rw [hpre, heH] at hsp
  have hB : (0 : ℤ) < C.B := by exact_mod_cast C.B_pos
  rw [sub_mul, one_mul]
  have hprod : 0 ≤ (C.B : ℤ) * C.rightSlope α := mul_nonneg hB.le hS
  omega

theorem dA_large : 5 * C.H + 1 < (C.dA : ℤ) := by
  have hsp := C.ordinary.spacing_eq
  have heH : C.ordinary.H = C.H := rfl
  rw [heH] at hsp
  have := C.ordinary.leftMax_nonneg
  have := C.H_nonneg
  have := C.ordinary.span_nonneg
  unfold dA
  push_cast
  change 5 * C.H + 1 < (C.ordinary.spacing : ℤ) + 1
  omega

/-- The period tested in each finite grid is known before choosing the next mesh. -/
noncomputable def periodicSteps (limit : ℕ) : Finset ℕ :=
  ((Finset.range limit).erase 0).image (fun p => p * C.monoidCard.factorial * C.B)

theorem periodicSteps_positive (limit : ℕ) (x : ℕ) (hx : x ∈ C.periodicSteps limit) : 0 < x := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  exact Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hp))
    (Nat.factorial_pos _)) C.B_pos

theorem periodicSteps_mem {p limit : ℕ} (hp : 0 < p) (hlimit : p < limit) :
    p * C.monoidCard.factorial * C.B ∈ C.periodicSteps limit :=
  Finset.mem_image.mpr ⟨p, Finset.mem_erase.mpr ⟨hp.ne', Finset.mem_range.mpr hlimit⟩, rfl⟩

end OuterScales

/-- Centers ordered left reference, ordinary search, main role, and extra search.
The gap covers every reading window and every cut relative to its center. -/
structure OuterPlacement where
  scales : OuterScales
  gap : ℤ
  gap_pos : 0 < gap
  gap_dvd : (scales.B : ℤ) ∣ gap
  earlyEnd : ℤ
  lag : ℤ

namespace OuterPlacement

variable (C : OuterPlacement) {g : ℕ} (α : Type*) [Fintype α]

def leftCenter : ℤ := C.gap

def ordinaryCenter (j : Fin (g + 1)) : ℤ := (2 * (j.val : ℤ) + 2) * C.gap

def mainCenter (j : Fin g) : ℤ := (2 * (j.val : ℤ) + 3) * C.gap

def extraCenter (g : ℕ) : ℤ := (2 * g + 4) * C.gap

noncomputable def offsets (r : Role g) (u : Fin C.scales.B) : Finset ℤ :=
  match r with
  | .left => C.scales.leftRole.offsets C.leftCenter
  | .ordinary j =>
    (C.scales.ordinaryRole α).offsets
      (C.ordinaryCenter j + C.scales.ordinary.right (C.scales.ordinaryRole α).extension u.val)
  | .main j => progressionOffsets (C.mainCenter j) C.scales.B C.scales.meshMain
  | .extra =>
    (C.scales.extraRole α).offsets
      (C.extraCenter g + (C.scales.extra α).right (C.scales.extraRole α).extension u.val)

noncomputable def sources (g : ℕ) : EpisodeOuter.Sources α g C.scales.B :=
  let h := (C.scales.extra α).right (C.scales.extraRole α).extension ((C.scales.B : ℤ) - 1)
  let left : SearchSource α :=
    ⟨C.scales.dA, C.scales.leftSeed, C.scales.leftRule α, C.leftCenter, fun _ => -(C.scales.dA : ℤ),
      fun _ => C.scales.dA, C.scales.mainSpan, 0⟩
  let right : SearchSource α :=
    ⟨(C.scales.extra α).spacing, C.scales.extraSeed α, C.scales.extraRule α,
      C.extraCenter g + h / 2, fun _ => 0, fun _ => 0, C.scales.mainSpan, 0⟩
  ⟨C.earlyEnd, C.lag,
    ⟨left, right, (C.scales.extra α).spacing + h / 2, C.scales.rightSlope α, C.scales.rightSpan α⟩,
    (fun j => ⟨C.scales.ordinary.spacing, C.scales.ordinarySeed, C.scales.ordinaryRule α,
      C.ordinaryCenter j, C.scales.ordinary.left, C.scales.ordinary.right (C.scales.ordinaryRole α).extension,
      C.scales.mainSpan, (C.scales.ordinaryRole α).extension⟩),
    ⟨(C.scales.extra α).spacing, C.scales.extraSeed α, C.scales.extraRule α, C.extraCenter g,
      (C.scales.extra α).left, (C.scales.extra α).right (C.scales.extraRole α).extension,
      C.scales.mainSpan, (C.scales.extraRole α).extension⟩, C.offsets α⟩

theorem offsets_dvd (r : Role g) (u : Fin C.scales.B) (a : ℤ) (ha : a ∈ C.offsets α r u) :
    (C.scales.B : ℤ) ∣ a := by
  cases r with
  | left => exact C.scales.leftRole.offsets_dvd C.gap_dvd _ ha
  | ordinary j =>
    have h₁ : (C.scales.B : ℤ) ∣ C.ordinaryCenter j := C.gap_dvd.trans (dvd_mul_left _ _)
    have h₂ : (C.scales.B : ℤ) ∣ C.scales.ordinary.right (C.scales.ordinaryRole α).extension u.val :=
      (dvd_mul_left _ (2 : ℤ)).trans (C.scales.ordinary.right_dvd _ _)
    exact (C.scales.ordinaryRole α).offsets_dvd (dvd_add h₁ h₂) _ ha
  | main j =>
    exact progressionOffsets_dvd (C.gap_dvd.trans (dvd_mul_left _ _)) (dvd_refl (C.scales.B : ℤ)) _ ha
  | extra =>
    have h₁ : (C.scales.B : ℤ) ∣ C.extraCenter g := C.gap_dvd.trans (dvd_mul_left _ _)
    have h₂ : (C.scales.B : ℤ) ∣ (C.scales.extra α).right (C.scales.extraRole α).extension u.val :=
      (dvd_mul_left _ (2 : ℤ)).trans ((C.scales.extra α).right_dvd _ _)
    exact (C.scales.extraRole α).offsets_dvd (dvd_add h₁ h₂) _ ha

theorem main_diameter (j : Fin g) (u : Fin C.scales.B) {a b : ℤ}
    (ha : a ∈ C.offsets α (.main j) u) (hb : b ∈ C.offsets α (.main j) u) :
    |a - b| ≤ C.scales.mainSpan := by
  have ha' := progressionOffsets_bounds (show (0 : ℤ) ≤ C.scales.B by positivity) ha
  have hb' := progressionOffsets_bounds (show (0 : ℤ) ≤ C.scales.B by positivity) hb
  unfold OuterScales.mainSpan
  rw [mul_comm]
  exact abs_le.mpr ⟨by omega, by omega⟩

theorem right_diameter (r : Role g) (hr : r ≠ .extra) (u : Fin C.scales.B) {a b : ℤ}
    (ha : a ∈ C.offsets α r u) (hb : b ∈ C.offsets α r u) :
    |a - b| ≤ C.scales.rightSpan α := by
  cases r with
  | left =>
    exact (C.scales.leftRole.offsets_diameter ha hb).trans ((le_max_left _ _).trans (le_max_right _ _))
  | ordinary j =>
    exact ((C.scales.ordinaryRole α).offsets_diameter ha hb).trans ((le_max_right _ _).trans (le_max_right _ _))
  | main j => exact (C.main_diameter α j u ha hb).trans (le_max_left _ _)
  | extra => exact (hr rfl).elim

theorem ordinary_window_spacing (g : ℕ) (j : Fin (g + 1)) (v : ℤ → α) :
    (((C.sources α g).ordinary j).window v).Spacing C.scales.B C.scales.H := by
  apply C.scales.ordinary.window_spacing
  exact (C.scales.ordinaryRule α).separated v

theorem extra_window_spacing (g : ℕ) (v : ℤ → α) :
    ((C.sources α g).extra.window v).Spacing C.scales.B C.scales.H := by
  apply (C.scales.extra α).window_spacing
  exact (C.scales.extraRule α).separated v

theorem reference_spacing (g : ℕ) (v : ℤ → α) :
    ((C.sources α g).references.references v).Spacing C.scales.B C.scales.H := by
  refine ⟨(C.scales.leftRule α).separated v, ?_, ?_, (C.scales.extraRule α).separated v,
    C.scales.rightSpan_nonneg α, ?_, C.scales.rightBounds α⟩
  · have := C.scales.dA_large
    have := C.scales.H_nonneg
    change (0 : ℤ) < C.scales.dA
    omega
  · have := C.scales.dA_large
    have := C.scales.H_nonneg
    change 2 * C.scales.H < C.scales.dA
    omega
  · change 2 * C.scales.H + 2 * C.scales.rightSpan α < C.scales.rightSlope α
    unfold OuterScales.rightSlope
    omega

end OuterPlacement

end StarHeight.Params
