module

public import StarHeight.ParamsConcreteProgram

/-! Numerical consequences shared by the two physical receivers. -/

@[expose] public section

open scoped Classical

namespace StarHeight.Params.EarlyScales

variable {E α M : Type*} [Fintype E] [Fintype α] [Monoid M] [Fintype M]
  {g K r : ℕ} {C : EpisodeCompetition.Compact E K r} {j : E → Fin g}
  (S : EarlyScales C g (Fintype.card M) j)

omit [Monoid M] in
theorem rejectBound_seed :
    (S.periodFloor : ℤ)^2 + S.earlyEnd ≤ S.rejectBound α := by
  have hS := S.menu.size_nonneg
  have hI := S.earlyEnd_nonneg
  have hR : 0 ≤ preliminaryRadius α S.periodFloor S.firstSeed :=
    (Int.natCast_nonneg _).trans (preliminaryRule (α := α) _ _ S.floor_large (Nat.lt_succ_self _)).radius_ge
  unfold rejectBound
  rw [Int.toNat_of_nonneg (by positivity)]
  omega

end StarHeight.Params.EarlyScales

namespace StarHeight.Params.EarlyScales.Concrete

variable {α M : Type*} [Fintype α] [Monoid M] [Fintype M]
  {g K r k : ℕ}
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j} {ε : Fin k → ℤ}
  {T : FreeMonoid α →* M} {E : ℤ} (B : Concrete S ε T E)

local notation "P" => B.clocks.placement
local notation "Q" => B.clocks.placement.placement.scales
local notation "D" => B.clocks.terminalSizes
local notation "π" => ((2:ℤ)^r*B.ell)

theorem floor_le_left : S.periodFloor ≤ (P).sources.references.leftSource.d :=
  B.floor_le_ordinary.trans (Nat.le_succ _)

theorem floor_le_right : S.periodFloor ≤ (P).sources.references.rightSource.d := by
  have hQ : (S.periodFloor : ℤ) ≤ ((Q).extra α).preliminary := by
    change (S.periodFloor : ℤ) ≤
      (((((Q).B : ℤ)*(Q).rightSlope α+(Q).rightSpan α+(Q).dA+(S.periodFloor+S.rejectBound α : ℕ)+1).toNat : ℕ) : ℤ)
    have hS : 0 ≤ (Q).rightSlope α := (P).referenceBands.slope_nonneg
    have hW := (Q).rightSpan_nonneg α
    have hZ : 0 ≤ ((Q).B : ℤ)*(Q).rightSlope α := by positivity
    have hP : (0 : ℤ) ≤ (Q).dA := by positivity
    have he : 0 ≤ ((Q).B : ℤ)*(Q).rightSlope α+(Q).rightSpan α+(Q).dA+(S.periodFloor+S.rejectBound α : ℕ)+1 := by positivity
    rw [Int.toNat_of_nonneg he]
    omega
  have hExtra := ((Q).extra α).spacing_eq
  have heH := ((Q).extra α).H_nonneg
  have heS := ((Q).extra α).span_nonneg
  have heL := ((Q).extra α).leftMax_nonneg
  change S.periodFloor ≤ ((Q).extra α).spacing
  omega

theorem long60 : 60*π ≤ B.restart := by
  have h := B.restart_large
  have hp : 0 < π := by have := B.ell_pos; positivity
  omega

theorem receiver_head_room (hE : 0 ≤ E) :
    100*(B.clocks.lag+(D).head α+(P).lastOffset) < 66*B.restart := by
  have hr := B.ell_large
  unfold ClockLayout.separationRadius at hr
  have hn := B.restart_large
  have hπ : (B.ell : ℤ) ≤ π := by
    apply le_mul_of_one_le_left (by positivity)
    exact one_le_pow₀ (by decide)
  have hL := S.earlyEnd_nonneg.trans B.clocks.early_le_lag
  have hH := B.head_nonneg
  have hS := (P).lastOffset_nonneg
  have hM := S.margin_pos
  have hA : (0 : ℤ) ≤ (D).adjustLength := by positivity
  have hR : (0 : ℤ) ≤ S.rejectBound α := by positivity
  have hU : 0 ≤ (B.clocks.normalization B.phases E).bound := by
    unfold Normalization.bound
    have := (B.clocks.normalization B.phases E).lead_nonneg
    positivity
  omega

theorem receiver_test_room (hE : 0 ≤ E) :
    S.earlyEnd+(S.rejectBound α : ℤ) ≤ B.restart-11*π := by
  have hr := B.ell_large
  unfold ClockLayout.separationRadius at hr
  have hn := B.restart_large
  have hπ : (B.ell : ℤ) ≤ π := by
    apply le_mul_of_one_le_left (by positivity)
    exact one_le_pow₀ (by decide)
  have hL := B.clocks.early_le_lag
  have hI := S.earlyEnd_nonneg
  have hH := B.head_nonneg
  have hS := (P).lastOffset_nonneg
  have hM := S.margin_pos
  have hA : (0 : ℤ) ≤ (D).adjustLength := by positivity
  have hR : (0 : ℤ) ≤ S.rejectBound α := by positivity
  have hU : 0 ≤ (B.clocks.normalization B.phases E).bound := by
    unfold Normalization.bound
    have := (B.clocks.normalization B.phases E).lead_nonneg
    positivity
  omega

end StarHeight.Params.EarlyScales.Concrete
