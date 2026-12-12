module

public import StarHeight.ParamsOuterLayout
public import StarHeight.EpisodeOuterLocality
public import StarHeight.EpisodeOuterFull
public import StarHeight.HeadBands

/-! A common gap separates each search from the adjacent roles. -/

@[expose] public section

open OAI.GeneralizedStarHeight LocalMarkers
open StarHeight.EpisodeOuter
open scoped Classical

namespace StarHeight.Params

namespace OuterScales

variable (C : OuterScales) (α : Type*) [Fintype α]

noncomputable def leftExtent : ℤ :=
  C.dA + (C.leftRule α).r + C.leftRole.padding + C.leftRole.span

noncomputable def ordinaryExtent : ℤ :=
  C.ordinary.right (C.ordinaryRole α).extension ((C.B : ℤ)-1) +
    (C.ordinaryRule α).r + (C.ordinaryRole α).extension + C.mainSpan

noncomputable def extraExtent : ℤ :=
  (C.extra α).right (C.extraRole α).extension ((C.B : ℤ)-1) +
    (C.extraRule α).r + (C.extraRole α).extension +
    (C.extra α).spacing + ((C.B : ℤ)-1) * C.rightSlope α + C.rightSpan α + C.mainSpan

noncomputable def extent : ℤ :=
  max (C.leftExtent α) (max (C.ordinaryExtent α) (max (C.extraExtent α) C.mainSpan))

theorem extent_nonneg : 0 ≤ C.extent α := by
  have h : 0 ≤ C.mainSpan := by unfold mainSpan; positivity
  exact h.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem leftExtent_le : C.leftExtent α ≤ C.extent α := le_max_left _ _
theorem ordinaryExtent_le : C.ordinaryExtent α ≤ C.extent α :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem extraExtent_le : C.extraExtent α ≤ C.extent α :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
theorem mainSpan_le : C.mainSpan ≤ C.extent α :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

end OuterScales

structure PlacedOuter (α : Type*) [Fintype α] (g : ℕ) where
  placement : OuterPlacement
  gap_large : 2 * placement.scales.extent α < placement.gap
  lag_large : placement.earlyEnd ≤ placement.lag
  early_nonneg : 0 ≤ placement.earlyEnd

namespace PlacedOuter

variable {α : Type*} [Fintype α] {g : ℕ}

noncomputable def create (C : OuterScales) (g : ℕ) (early lag : ℤ)
    (hearly : 0 ≤ early) (hlag : early ≤ lag) : PlacedOuter α g := by
  let e := C.extent α
  let gap : ℤ := (C.B : ℤ)*(2*e+1)
  have hB : (1 : ℤ) ≤ C.B := by exact_mod_cast C.B_pos
  have he := C.extent_nonneg α
  have hh : 2*e+1 ≤ gap :=
    le_mul_of_one_le_left (by dsimp [e]; omega) hB
  exact ⟨⟨C,gap,by dsimp [e] at hh; omega,dvd_mul_right _ _,early,lag⟩,
    by change 2*e < gap; omega,hlag,hearly⟩

variable (P : PlacedOuter α g)

local notation "C" => P.placement
local notation "Q" => P.placement.scales
local notation "e" => P.placement.scales.extent α

noncomputable def sources : Sources α g (Q).B := (C).sources α g

noncomputable def lastOffset : ℤ := (C).extraCenter g + e

theorem lastOffset_nonneg : 0 ≤ P.lastOffset := by
  have := (C).gap_pos
  have := (Q).extent_nonneg α
  unfold lastOffset OuterPlacement.extraCenter
  positivity

def roleCenter (r : Role g) : ℤ := match r with
  | .left => (C).leftCenter
  | .ordinary j => (C).ordinaryCenter j
  | .main j => (C).mainCenter j
  | .extra => (C).extraCenter g

theorem roleCenter_le (r : Role g) : P.roleCenter r ≤ (C).extraCenter g := by
  have hm : ∀ s ≤ (2 * (g : ℤ) + 4), s*(C).gap ≤ (C).extraCenter g := by
    intro s hs
    unfold OuterPlacement.extraCenter
    exact mul_le_mul_of_nonneg_right hs (C).gap_pos.le
  cases r with
  | left =>
    change (C).gap ≤ _
    simpa only [one_mul] using hm 1 (by omega)
  | ordinary j =>
    apply hm
    have := j.isLt
    omega
  | main j =>
    apply hm
    have := j.isLt
    omega
  | extra => rfl

theorem roleCenter_ge (r : Role g) : (C).gap ≤ P.roleCenter r := by
  cases r with
  | left => exact le_rfl
  | ordinary j =>
    change (C).gap ≤ (2 * (j.val : ℤ) + 2) * (C).gap
    exact le_mul_of_one_le_left (C).gap_pos.le (by omega)
  | main j =>
    change (C).gap ≤ (2 * (j.val : ℤ) + 3) * (C).gap
    exact le_mul_of_one_le_left (C).gap_pos.le (by omega)
  | extra =>
    change (C).gap ≤ (2 * (g : ℤ) + 4) * (C).gap
    exact le_mul_of_one_le_left (C).gap_pos.le (by omega)

theorem offset_bounds {r : Role g} {u : Fin (Q).B} {a : ℤ} (ha : a ∈ (C).offsets α r u) :
    P.roleCenter r ≤ a ∧ a ≤ P.roleCenter r+e := by
  have hu : (0 : ℤ) ≤ u.val := by positivity
  have hu' : (u.val : ℤ) < (Q).B := by exact_mod_cast u.isLt
  cases r with
  | left =>
    obtain ⟨h₁,h₂⟩ := PeriodicRoleSizes.offsets_bounds _ ha
    have hp : 0 ≤ (Q).leftRole.padding := by have := (Q).leftRole.radius_nonneg; unfold PeriodicRoleSizes.padding; positivity
    have he := (Q).leftExtent_le α
    have hr := ((Q).leftRule α).radius_ge
    have hd : (0 : ℤ) ≤ (Q).dA := by positivity
    have h := (Q).leftRole.radius_nonneg
    unfold OuterScales.leftExtent at he
    dsimp [roleCenter]
    exact ⟨by omega,by omega⟩
  | ordinary j =>
    obtain ⟨h₁,h₂⟩ := PeriodicRoleSizes.offsets_bounds _ ha
    have hright := (Q).ordinary.right_le_max ((Q).ordinaryRole α).extension hu'
    have hright' := (Q).ordinary.right_ge_base ((Q).ordinaryRole α).extension hu
    have hbase := (Q).ordinary.right_base_large
    have hl := (Q).ordinary.leftMax_nonneg
    have hpad := ((Q).ordinaryRole α).padding_ge
    have hrad := ((Q).ordinaryRole α).radius_nonneg
    have hz : (0 : ℤ) ≤ (Q).ordinary.spacing := by positivity
    have he := (Q).ordinaryExtent_le α
    have hr := ((Q).ordinaryRule α).radius_ge
    have hms : 0 ≤ (Q).mainSpan := by unfold OuterScales.mainSpan; positivity
    unfold OuterScales.ordinaryExtent at he
    have hExt : ((Q).ordinaryRole α).padding + ((Q).ordinaryRole α).span ≤ ((Q).ordinaryRole α).extension := by
      unfold PeriodicRoleSizes.extension
      omega
    change (Q).ordinary.right ((Q).ordinaryRole α).extension (((Q).B : ℤ)-1) +
      ((Q).ordinaryRule α).r + ((Q).ordinaryRole α).extension + (Q).mainSpan ≤ e at he
    change _ ≤ (Q).ordinary.right ((Q).ordinaryRole α).extension (((Q).B : ℤ)-1) at hright
    have hpad0 : 0 ≤ ((Q).ordinaryRole α).padding := by unfold PeriodicRoleSizes.padding; positivity
    dsimp [roleCenter]
    omega
  | main j =>
    obtain ⟨h₁,h₂⟩ := progressionOffsets_bounds (show 0 ≤ ((Q).B : ℤ) by positivity) ha
    have he := (Q).mainSpan_le α
    unfold OuterScales.mainSpan at he
    rw [mul_comm] at he
    exact ⟨h₁,by dsimp [roleCenter]; omega⟩
  | extra =>
    obtain ⟨h₁,h₂⟩ := PeriodicRoleSizes.offsets_bounds _ ha
    have hright := ((Q).extra α).right_le_max ((Q).extraRole α).extension hu'
    have hright' := ((Q).extra α).right_ge_base ((Q).extraRole α).extension hu
    have hbase := ((Q).extra α).right_base_large
    have hl := ((Q).extra α).leftMax_nonneg
    have hpad := ((Q).extraRole α).padding_ge
    have hrad := ((Q).extraRole α).radius_nonneg
    have hz : (0 : ℤ) ≤ ((Q).extra α).spacing := by positivity
    have he := (Q).extraExtent_le α
    have hr := ((Q).extraRule α).radius_ge
    have hB : (1 : ℤ) ≤ (Q).B := by exact_mod_cast (Q).B_pos
    have hs : 0 ≤ (Q).rightSlope α := by unfold OuterScales.rightSlope; linarith [(Q).H_nonneg,(Q).rightSpan_nonneg α]
    have hbs : 0 ≤ (((Q).B : ℤ)-1)*(Q).rightSlope α := mul_nonneg (by omega) hs
    have hw := (Q).rightSpan_nonneg α
    have hms : 0 ≤ (Q).mainSpan := by unfold OuterScales.mainSpan; positivity
    unfold OuterScales.extraExtent at he
    have hExt : ((Q).extraRole α).padding + ((Q).extraRole α).span ≤ ((Q).extraRole α).extension := by
      unfold PeriodicRoleSizes.extension
      omega
    change _ ≤ ((Q).extra α).right ((Q).extraRole α).extension (((Q).B : ℤ)-1) at hright
    have hpad0 : 0 ≤ ((Q).extraRole α).padding := by unfold PeriodicRoleSizes.padding; positivity
    dsimp [roleCenter]
    omega

theorem offsets_range {r : Role g} {u : Fin (Q).B} {a : ℤ} (ha : a ∈ P.sources.offsets r u) :
    (C).gap ≤ a ∧ a ≤ P.lastOffset := by
  obtain ⟨h₁,h₂⟩ := P.offset_bounds ha
  unfold lastOffset
  exact ⟨(P.roleCenter_ge r).trans h₁,by have := P.roleCenter_le r; omega⟩

theorem offsets_span {r r' : Role g} {u u' : Fin (Q).B} {a a' : ℤ}
    (ha : a ∈ P.sources.offsets r u) (ha' : a' ∈ P.sources.offsets r' u') :
    |a-a'| ≤ P.lastOffset := by
  obtain ⟨h₁,h₂⟩ := P.offsets_range ha
  obtain ⟨h₃,h₄⟩ := P.offsets_range ha'
  have := (C).gap_pos
  exact abs_le.mpr ⟨by omega,by omega⟩

end PlacedOuter
end StarHeight.Params
