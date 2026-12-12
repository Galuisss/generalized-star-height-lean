module

public import StarHeight.ParamsAssembly

/-! Install the early recurrence and its physical read bounds on the chosen scale. -/

@[expose] public section

open OAI.GeneralizedStarHeight RightRegular
open StarHeight.EarlyPlan StarHeight.EpisodeTerminal
open scoped Classical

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

noncomputable def terminalBase : Parameters α B.clocks.Value :=
  B.clocks.terminal B.phases B.adjust E B.ell B.restart

noncomputable def scheme : Scheme α M g K r := S.scheme (P) B.terminalBase

noncomputable def parameters := B.scheme.terminal B.terminalBase

theorem head_ge : (P).lastOffset ≤ (D).head α :=
  (D).outerHead_le_head (α := α)

theorem head_nonneg : 0 ≤ (D).head α := (P).lastOffset_nonneg.trans B.head_ge

theorem floor_le_ordinary : S.periodFloor ≤ (Q).ordinary.spacing := by
  have h := (Q).ordinary.spacing_eq
  have he : ((Q).ordinary.preliminary : ℤ) = (S.periodFloor : ℤ)+S.rejectBound α := by
    change ((S.periodFloor+S.rejectBound α : ℕ) : ℤ) = _
    push_cast
    rfl
  rw [he] at h
  have hH : (Q).ordinary.H = S.margin := rfl
  rw [hH] at h
  have := (Q).ordinary.leftMax_nonneg
  have := (Q).ordinary.span_nonneg
  have := S.margin_pos
  have : (0 : ℤ) ≤ S.rejectBound α := by positivity
  omega

theorem floor_le_terminal : S.periodFloor ≤ (D).spacing := by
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
  have he : (S.periodFloor : ℤ) ≤ ((Q).extra α).spacing := by omega
  have hd := (D).spacing_eq
  change ((D).spacing : ℤ) = 10*((((D).Be : ℤ)*(D).slope)+(D).H+(D).span+((Q).extra α).spacing+1)+1 at hd
  have hH := (D).H_nonneg
  have hW := (D).span_nonneg
  have hA : 0 ≤ ((D).Be : ℤ)*(D).slope := by have := (D).slope_pos; positivity
  omega

theorem margin_le_span : S.margin ≤ (P).lastOffset := by
  have hB := S.outerMod_large
  have hH := S.margin_pos
  have hW := (Q).mainSpan_le α
  have hb : (S.outerMod : ℤ) ≤ (Q).mainSpan := by
    change (S.outerMod : ℤ) ≤ (S.outerMod : ℤ)*(Q).meshMain
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast (Q).main_pos)
  have h := (P).roleCenter_ge .extra
  change (P).placement.gap ≤ (P).placement.extraCenter g at h
  have hg := (P).placement.gap_pos
  unfold PlacedOuter.lastOffset
  omega

theorem restart_positive : 0 < B.restart := by
  have hWidthPos : 0 < π := by have := B.ell_pos; positivity
  have hr := B.search_room
  have hs := B.head_nonneg
  have hL := S.earlyEnd_nonneg.trans B.clocks.early_le_lag
  omega

theorem restart_cast : (B.restart.toNat : ℤ) = B.restart :=
  Int.toNat_of_nonneg B.restart_positive.le

theorem exists_recordLayout :
    ∃ L : Record.Layout (Slot M g K r) g S.periodFloor B.restart.toNat (Fintype.card M),
      L.index = (fun i => j i.1) ∧ L.position = B.scheme.position ∧
      L.boundary = EpisodeCompetition.Compact.edges g r S.width := by
  have hN : 0 < B.restart.toNat := by have := B.restart_cast; have := B.restart_positive; omega
  have hWidthPos : 0 < π := by have := B.ell_pos; positivity
  have hSeed : (S.periodFloor : ℤ)^2 ≤ (D).seedLength := by
    have h := B.floor_le_terminal
    have h' : (S.periodFloor : ℤ) ≤ (D).spacing := by exact_mod_cast h
    have he := pow_le_pow_left₀ (show (0 : ℤ) ≤ S.periodFloor by positivity) h' 2
    unfold TerminalSizes.seedLength
    push_cast
    nlinarith [sq_nonneg ((D).spacing : ℤ)]
  have hHead : ((D).seedLength : ℤ) ≤ (D).head α := by
    unfold TerminalSizes.head TerminalSizes.offset
    have := (D).outerHead_nonneg
    have := (D).span_nonneg
    have := (D).H_nonneg
    have := (D).width_nonneg
    have := (Int.natCast_nonneg _).trans ((D).rule α).radius_ge
    have hAdj : 0 ≤ ((D).adjustLength : ℤ) := by positivity
    have ha : 0 ≤ (D).auxiliary := by unfold TerminalSizes.auxiliary; omega
    omega
  have hL := B.clocks.early_le_lag
  have hRoom := B.search_room
  refine S.layout B.restart.toNat ?_ hN ?_
  · rw [B.restart_cast]
    change S.earlyEnd+(S.periodFloor : ℤ)^2 ≤ B.restart
    omega
  · intro p hp hp'
    have h := B.restart_periods p hp ((Nat.le_of_lt hp').trans B.floor_le_terminal)
    rw [←B.restart_cast] at h
    exact_mod_cast h

noncomputable def recordLayout : Record.Layout (Slot M g K r) g S.periodFloor B.restart.toNat (Fintype.card M) :=
  B.exists_recordLayout.choose

theorem recordLayout_index : B.recordLayout.index = (fun i => j i.1) := B.exists_recordLayout.choose_spec.1
theorem recordLayout_position : B.recordLayout.position = B.scheme.position := B.exists_recordLayout.choose_spec.2.1
theorem recordLayout_boundary : B.recordLayout.boundary = EpisodeCompetition.Compact.edges g r S.width :=
  B.exists_recordLayout.choose_spec.2.2

theorem matchBounds : B.scheme.MatchBounds B.terminalBase := by
  have hW := B.normalization_room
  exact S.matchBounds_of_numeric (P) (by positivity) (B.clocks.normalization B.phases E) rfl B.ell B.restart
    B.clocks.final.clock B.clocks.spec.W (TemplatePhases.adjustmentFn B.adjust)
    (by exact_mod_cast B.ell_pos) rfl B.margin_le_span (by change S.margin+(B.clocks.normalization B.phases E).bound ≤ π; omega)
    B.search_room

noncomputable def program (hIndex : ∀ a, j a = a.2.1.j)
    (β : EarlyState.Shift M (EarlyState.Space M) (ZMod 2) g)
    (F : (ℤ → α) → ℤ → EarlyState.Frame M) (σ : List α → V M) :
    Program α B.clocks.Value M g K r S.periodFloor B.restart.toNat :=
  ⟨B.terminalBase,B.scheme,T,B.recordLayout,congrFun B.recordLayout_position,
    fun i => by rw [B.recordLayout_index]; exact hIndex i.1,
    B.matchBounds, B.restart_cast.symm, by
      have h := B.search_room
      have hs := B.head_nonneg
      have hl := S.earlyEnd_nonneg.trans B.clocks.early_le_lag
      have hp : 0 < π := by have := B.ell_pos; positivity
      change 11*(((2^r : ℕ) : ℤ)*B.ell) < B.restart
      push_cast
      omega,
    β,F,σ⟩

theorem windows_and_before (hIndex : ∀ a, j a = a.2.1.j)
    (β : EarlyState.Shift M (EarlyState.Space M) (ZMod 2) g)
    (F : (ℤ → α) → ℤ → EarlyState.Frame M) (σ : List α → V M) :
    let U := B.program hIndex β F σ
    (∀ f t k, k-t ∈ U.S.positions → U.S.Window U.A t k (U.E.evaluate f t).ending) ∧
    ∀ f t, t+U.I ≤ (U.E.evaluate f t).ending := by
  dsimp only
  have hL := B.clocks.lag_larger
  have hHr := B.normalization_room
  have hMr := S.margin_pos
  have hAr := B.adjust_room
  have hAd : (0 : ℤ) ≤ (D).adjustLength := by positivity
  have H := S.windows_of_numeric (P) (by positivity) (B.clocks.normalization B.phases E) rfl B.ell B.restart
    B.clocks.final.clock B.clocks.spec.W (TemplatePhases.adjustmentFn B.adjust)
    (by exact_mod_cast B.ell_pos) rfl le_rfl
    (by change S.margin+(B.clocks.normalization B.phases E).bound ≤ π; omega)
    (by change 2*S.margin+(D).adjustLength ≤ π; omega)
    (by change S.earlyEnd+8*S.margin+1 ≤ B.clocks.lag; omega)
    B.search_room B.cut_room
  refine ⟨H.1,?_⟩
  intro f t
  have he : (B.program hIndex β F σ).I = S.earlyEnd := by
    unfold Program.I
    change B.recordLayout.boundary (Fin.last g) = S.earlyEnd
    rw [B.recordLayout_boundary]
    rfl
  rw [he]
  exact H.2 f t

theorem smallWindows (hIndex : ∀ a, j a = a.2.1.j)
    (β : EarlyState.Shift M (EarlyState.Space M) (ZMod 2) g)
    (F : (ℤ → α) → ℤ → EarlyState.Frame M) (σ : List α → V M) :
    (B.program hIndex β F σ).SmallWindows := by
  have hL := B.clocks.lag_larger
  have hM := S.margin_pos
  have hAd : (0 : ℤ) ≤ (D).adjustLength := by positivity
  have hR := B.search_room
  have hP : 0 < π := by have := B.ell_pos; positivity
  have hCut := B.cut_room
  have hNear := B.normalization_room
  have hNrm : 0 ≤ (B.clocks.normalization B.phases E).bound := by
    unfold Normalization.bound
    have := (B.clocks.normalization B.phases E).lead_nonneg
    positivity
  have hN := B.restart_large
  exact (P).program_small_windows (by positivity) (B.clocks.normalization B.phases E) rfl B.ell B.restart
    B.clocks.final.clock B.clocks.spec.W (TemplatePhases.adjustmentFn B.adjust)
    (B.program hIndex β F σ) rfl B.restart_cast.symm rfl
    (fun p hp => by change p ≤ S.earlyEnd; have := (S.position_room hp).2; have := (S.position_room hp).1; omega)
    B.floor_le_ordinary B.floor_le_terminal
    (by change S.earlyEnd+S.margin ≤ B.clocks.lag; omega)
    (by change B.clocks.lag+(D).head α ≤ B.restart; omega)
    (by change B.clocks.lag+(P).lastOffset+S.margin ≤ B.restart; omega)
    (fun _ hv s => B.phases.normalization_small B.clocks.final.period_pos (by positivity)
      (B.clocks.lead_pos E).le B.clocks.coprime_template B.floor_le_terminal (fun c hc => (B.small c hc).2) hv s)

end StarHeight.Params.EarlyScales.Concrete
