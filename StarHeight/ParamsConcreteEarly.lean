module

public import StarHeight.ParamsConcreteProgram
public import StarHeight.EpisodeEarlyGeometry
public import StarHeight.ParamsPhaseProperties
public import StarHeight.ParamsEarlyLoss

@[expose] public section

namespace StarHeight.Params.EarlyScales.Concrete

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers RightRegular
open EpisodeOuter EarlyPlan EarlyState EpisodeTerminal DeepExclusion DeepFilter
open scoped Classical

variable {α M : Type*} [Fintype α] [Nonempty α] [Monoid M] [Fintype M]
  {g K r k : ℕ} [NeZero g]
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j} {ε : Fin k → ℤ}
  {T : FreeMonoid α →* M} {E : ℤ} (B : Concrete S ε T E)
  (hIndex : ∀ a, j a = a.2.1.j) (β' : EarlyState.Shift M (EarlyState.Space M) (ZMod 2) g)
  (F : (ℤ → α) → ℤ → Frame M) (σ : List α → V M)

local notation "P" => B.clocks.placement
local notation "Q" => B.clocks.placement.placement.scales
local notation "D" => B.clocks.terminalSizes
local notation "π" => ((2:ℤ)^r*B.ell)
local notation "U" => (B.program hIndex β' F σ)
local notation "A" => (B.clocks.normalization B.phases E)

omit [NeZero g] [Nonempty α] in
theorem width_eq : B.parameters.scale.width = π := by
  change ((2^r : ℕ) : ℤ)*B.ell = _
  push_cast
  rfl

omit [NeZero g] [Nonempty α] in
theorem program_early : (U).I = (P).sources.earlyEnd := by
  unfold Program.I
  change B.recordLayout.boundary (Fin.last g) = S.earlyEnd
  rw [B.recordLayout_boundary]
  rfl

omit [NeZero g] [Nonempty α] in
theorem early_lt_width : (P).sources.earlyEnd ≤ π := by
  have he := S.earlyEnd_nonneg
  have hm := S.margin_pos
  have hs := S.menu.size_nonneg
  have hp := C.hp
  have hn := B.normalization_room
  have hb : 0 ≤ (A).bound := by unfold Normalization.bound; have := (A).lead_nonneg; positivity
  change S.earlyEnd ≤ π
  unfold EarlyScales.margin at hn
  omega

omit [NeZero g] [Nonempty α] in
theorem patch_fits : (P).placement.earlyEnd+B.parameters.adjustLength ≤ (P).placement.lag := by
  have h := B.clocks.lag_larger
  have hM := S.margin_pos
  change S.earlyEnd+(D).adjustLength ≤ B.clocks.lag
  omega

omit [Nonempty α] [NeZero g] in
set_option maxHeartbeats 1400000 in
/-- The early and completed frame windows lie between the corresponding
physical cut and the reported terminal endpoint. -/
theorem frameWindows (hLong : 60*π ≤ B.restart) : (U).FrameWindows (P).sources := by
  have hWidth : (U).E.scale.width = π := B.width_eq
  have hN : (U).E.scale.restartLength = B.restart := rfl
  have hπ : 0 < π := by have := B.ell_pos; positivity
  have hI := B.program_early hIndex β' F σ
  have hHead := B.search_room
  have hCut := B.cut_room
  have hEarly := B.early_lt_width
  have hPatch := B.patch_fits
  have hAdj := B.adjust_room
  have hMargin := S.margin_pos
  have hLast := (P).lastOffset_nonneg
  have hLag : 0 ≤ B.clocks.lag := S.earlyEnd_nonneg.trans B.clocks.early_le_lag
  refine {
    modulus := (Q).B_pos
    early := hI
    early_le := hWidth ▸ hEarly
    restart := by simpa only [hWidth,hN] using hLong
    adjustment := by change ((D).adjustLength:ℤ) ≤ 2*(U).E.scale.width; rw [hWidth]; omega
    standard := fun v s => (A).normalize_idempotent v s
    terminal_comp := ?_
    outer_comp := ?_
    outer_from_cut := ?_
    anchors := ?_
    contest := (B.windows_and_before hIndex β' F σ).1 }
  · intro a
    have hs : a ≤ a+B.clocks.lag+(D).outerHead+(D).span := by
      have := (D).outerHead_nonneg
      have := (D).span_nonneg
      omega
    rw [hN,hWidth]
    exact (D).terminal_before_head (α := α) (s := a+B.clocks.lag) hs (by rfl)
      (by have := B.search_room; omega)
  · intro a b hab
    have hN' : a+B.restart-11*π ≤ b := by simpa only [hN,hWidth] using hab
    exact (P).suffixWindows (U).E (s := a) (by have := (P).early_nonneg; omega) hPatch (by change a+B.clocks.lag+(P).lastOffset ≤ b; omega)
  · intro f s k hk
    have hk' := (S.position_room hk).2
    have hk₀ := (S.position_room hk).1
    have hend := ((U).E.length_bounds (U).geometry.bounds f s).1
    rw [hN,hWidth] at hend
    exact (P).suffixWindows (U).E (by change k ≤ s+S.earlyEnd; omega) hPatch (by change s+B.clocks.lag+(P).lastOffset ≤ ((U).E.evaluate f s).ending; omega)
  · intro s d hEnd
    rw [hWidth] at hEnd
    exact (P).anchorOrder (by change s+B.clocks.lag+(P).lastOffset ≤ d; omega)

set_option maxHeartbeats 1300000 in
noncomputable def exclusionSizes (M₀ : ℕ) (hLong : 60*π ≤ B.restart)
    (hHead : 100*(B.clocks.lag+(D).head α+(P).lastOffset) < 66*B.restart)
    (hSeed : (S.periodFloor:ℤ)^2+S.earlyEnd ≤ M₀)
    (hFit : S.earlyEnd+max (M₀:ℤ) (S.rejectBound α) ≤ B.restart-11*π)
    (hLeft : S.periodFloor ≤ (P).sources.references.leftSource.d)
    (hRight : S.periodFloor ≤ (P).sources.references.rightSource.d) :
    (U).ExclusionSizes M₀ (S.rejectBound α) := by
  have hWidth : (U).E.scale.width = π := B.width_eq
  have hN : (U).E.scale.restartLength = B.restart := rfl
  have hπ : 0 < π := by have := B.ell_pos; positivity
  have hI := B.program_early hIndex β' F σ
  have hIf : (U).I = S.earlyEnd := hI
  have hEarly := B.early_lt_width
  have hAA := B.adjust_room
  have hMargin := S.margin_pos
  have hCut := B.cut_room
  have hS := B.search_room
  have hHeadGe := B.head_ge
  have hSp : 0 ≤ (U).E.span := (P).lastOffset_nonneg
  have hLag : S.earlyEnd ≤ B.clocks.lag := B.clocks.early_le_lag
  have hLG := B.clocks.lag_larger
  refine {
    headLength := B.clocks.lag+(D).head α+(P).lastOffset
    early := by rw [hI,hWidth]; exact hEarly
    origin := ?_
    center := ?_
    headShort := by rw [hN]; exact hHead
    headPure := ?_
    standard := ?_
    seedOverlap := by rw [hIf]; exact hSeed
    adjust := ?_
    restart := by rw [hN,hWidth]; exact hLong
    length := by rw [hIf,hN,hWidth]; exact hFit }
  · intro a ha
    have ht := S.position_room ha
    exact ⟨ht.1.le,by rw [hIf]; omega⟩
  · intro s
    have hOff : (D).offset α ≤ (D).head α := by
      unfold TerminalSizes.head
      have := (D).width_nonneg
      have := (D).span_nonneg
      have := (D).H_nonneg
      have := (Int.natCast_nonneg _).trans ((D).rule α).radius_ge
      have hAux : 0 ≤ (D).auxiliary := by unfold TerminalSizes.auxiliary; positivity
      omega
    have hOffset : 0 ≤ (D).offset α := by
      unfold TerminalSizes.offset
      have := (D).outerHead_nonneg
      have := (D).span_nonneg
      have := (D).H_nonneg
      have := (D).width_nonneg
      have := (Int.natCast_nonneg _).trans ((D).rule α).radius_ge
      positivity
    change s+(U).I ≤ s+B.clocks.lag+(D).offset α ∧
      s+B.clocks.lag+(D).offset α ≤ s+(B.clocks.lag+(D).head α+(P).lastOffset)
    rw [hIf]
    exact ⟨by omega,by have := (P).lastOffset_nonneg; omega⟩
  · intro f v s hv he
    apply (U).small_head_of_placement P (fun _ _ => Iff.rfl) hLeft hRight B.floor_le_terminal hSp
      (B.clocks.lag+(D).head α+(P).lastOffset) _ (by rw [hIf]; exact hLag) (by change B.clocks.lag+(P).lastOffset ≤ _; have := B.head_nonneg; omega) f v s hv he
    intro s a ha
    have ha' : |a| ≤ (P).lastOffset := ha
    have ⟨hl,hr⟩ := abs_le.mp ha'
    exact (D).terminal_before_head (α := α) (s := s+B.clocks.lag+a)
      (by rw [hIf]; have := (D).outerHead_nonneg; have hspan : (D).span = (P).lastOffset := rfl; rw [hspan]; omega)
      (by change s+B.clocks.lag+(D).offset α+a = _; ring) (by omega)

  · intro v s hv
    exact B.phases.normalization_small B.clocks.final.period_pos (by positivity)
      (B.clocks.lead_pos E).le B.clocks.coprime_template B.floor_le_terminal
      (fun c hc => (B.small c hc).2) hv s
  · have hD : 2 ≤ (D).spacing := (D).spacing_ge
    change 0 < (D).adjustLength ∧ ((D).adjustLength:ℤ) ≤ 2*(U).E.scale.width
    rw [hWidth]
    exact ⟨by unfold TerminalSizes.adjustLength; positivity,by omega⟩

end StarHeight.Params.EarlyScales.Concrete
