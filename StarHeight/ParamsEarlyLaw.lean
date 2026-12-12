module

public import StarHeight.ParamsConcreteEarly
public import StarHeight.ParamsMessage
public import StarHeight.ParamsConcreteFront

@[expose] public section

namespace StarHeight.Params.EarlyScales.Concrete

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers RightRegular
open EpisodeOuter EarlyPlan EarlyState EpisodeTerminal DeepExclusion DeepFilter EpisodeDeep
open scoped Classical

variable {α M : Type*} [Fintype α] [Nonempty α] [Monoid M] [Fintype M]
  {g K r : ℕ} [NeZero g]
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j} {T : FreeMonoid α →* M} {E : ℤ}
  (B : Concrete S S.clockCorrection T E)
  (hIndex : ∀ a, j a = a.2.1.j) (β' : EarlyState.Shift M (EarlyState.Space M) (ZMod 2) g)
  (F : (ℤ → α) → ℤ → Frame M) (σ : List α → V M)

local notation "P" => B.clocks.placement
local notation "Q" => B.clocks.placement.placement.scales
local notation "D" => B.clocks.terminalSizes
local notation "π" => ((2:ℤ)^r*B.ell)
local notation "U" => (B.program hIndex β' F σ)

noncomputable def earlyAllow (D₀ : ℤ) : (ℤ → α) → ℤ → ℤ → Prop :=
  allow B.parameters S.indices B.referenceFields S.rejects S.periodFloor (S.rejectBound α)
    (S.rejectBound α) D₀

omit [NeZero g] in
theorem earlyAllow_reject (D₀ : ℤ) {f : ℤ → α} {k b : ℤ} (h : S.rejects f k) : ¬B.earlyAllow D₀ f k b :=
  preliminary_reject h

set_option maxHeartbeats 1600000 in
omit [NeZero g] in
theorem exclusionCounts (D₀ : ℤ) (hD : D₀ ≤ B.trackingTolerance) (hE : 0 ≤ E)
    (hEnough : 2*(128*EpisodeClock.netSize)+3 ≤ K) :
    (U).ExclusionCounts S.indices B.referenceFields S.rejects D₀ S.margin (2*(128*EpisodeClock.netSize)) := by
  have hπ : 0 < π := by have := B.ell_pos; positivity
  have hEll := B.ell_large
  have hI := B.program_early hIndex β' F σ
  have hMargin := S.margin_pos
  have hM : S.earlyEnd ≤ S.margin := by
    unfold EarlyScales.margin
    have := S.earlyEnd_nonneg
    have := S.menu.size_nonneg
    have := C.hp
    omega
  have hSep : 2*(D₀+S.margin)+S.earlyEnd ≤ B.clocks.separationRadius B.phases E := by
    unfold ClockLayout.separationRadius
    have hn : 0 ≤ (B.clocks.normalization B.phases E).bound := by
      unfold Normalization.bound
      have := (B.clocks.normalization B.phases E).lead_nonneg
      positivity
    have hL := S.earlyEnd_nonneg.trans B.clocks.early_le_lag
    have hHead := B.head_nonneg
    have hLast := (P).lastOffset_nonneg
    have hAdj : (0:ℤ) ≤ (D).adjustLength := by positivity
    have hTest : (0:ℤ) ≤ S.rejectBound α := by positivity
    unfold trackingTolerance frontHead at hD
    omega
  refine {
    preliminary := ?_
    clock := ?_
    stride := ?_
    residue := ?_
    shift := ?_
    shift_nonneg := S.margin_pos.le
    separated := ?_
    enough := hEnough }
  · intro f s a slots hs
    exact (U).preliminary_same_key S hIndex rfl f s a slots hs
  · intro z
    let dst := S.positions.filter (fun p => ∃ (i : Fin S.messageCount) (a : Bool),
      B.clocks.final.clock (z-p+positionVariant (B.offsets B.constantTemplate) S.clockCorrection i a-B.clocks.lag) ∈ B.clocks.spec.W)
    have hCount : dst.card ≤ 2*(128*EpisodeClock.netSize) := B.clocks.early_loss_count (B.offsets B.constantTemplate)
      (fun i => (B.offset_actual B.constantTemplate i).1) z
    apply (Finset.card_le_card (t := dst) ?_).trans hCount
    intro p hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨hp,i,hi,c,hc,hBad⟩ := hp
    change B.clocks.final.clock (z-p+B.offsets B.constantTemplate i+c-B.clocks.lag) ∈ B.clocks.spec.W at hBad
    simp only [dst,Finset.mem_filter]
    refine ⟨hp,i,?_⟩
    rcases hc with rfl|rfl
    · exact ⟨false,by simpa only [positionVariant,Bool.false_eq_true,ite_false,add_zero] using hBad⟩
    · refine ⟨true,?_⟩
      change B.clocks.final.clock
        (z-p+B.offsets B.constantTemplate i+S.clockCorrection i-B.clocks.lag) ∈ B.clocks.spec.W at hBad
      simpa only [positionVariant,ite_true,←add_assoc] using hBad
  · rw [hI]
    change S.earlyEnd+2*D₀ < (B.ell:ℤ)
    omega
  · intro p hp q hq hmod
    change p ≡ q [ZMOD (2:ℤ)^r] at hmod
    change p ∈ C.slots (EpisodeCompetition.Compact.translate j S.width) at hp
    change q ∈ C.slots (EpisodeCompetition.Compact.translate j S.width) at hq
    obtain ⟨a,ha⟩ := Set.mem_toFinset.mp hp
    obtain ⟨b,hb⟩ := Set.mem_toFinset.mp hq
    subst p q
    change _ % (2:ℤ)^r = _ % (2:ℤ)^r at hmod
    rw [C.residue,C.residue] at hmod
    exact congrArg (C.place _) (C.inj hmod)
  · intro i hi
    exact (S.mem_indices i).mp hi
  · intro i hi j hj hne hbad
    apply (B.offset_separated B.constantTemplate B.constantTemplate i j hne).2
    apply hbad.mono
    rw [hI]
    exact hSep

omit [Nonempty α] [Monoid M] [NeZero g] in
theorem small_seed_room : (S.periodFloor:ℤ)^2+S.earlyEnd ≤ S.rejectBound α := by
  have hR : 0 ≤ preliminaryRadius α S.periodFloor S.firstSeed :=
    (Int.natCast_nonneg _).trans (preliminaryRule _ _ S.floor_large (by unfold EarlyScales.firstSeed; omega)).radius_ge
  have hM := S.menu.size_nonneg
  have hI := S.earlyEnd_nonneg
  unfold EarlyScales.rejectBound
  rw [Int.toNat_of_nonneg (by positivity)]
  omega

set_option maxHeartbeats 1000000 in
theorem earlyLaw (D₀ : ℤ) (hD : D₀ ≤ B.trackingTolerance) (hE : 0 ≤ E)
    (hEnough : 2*(128*EpisodeClock.netSize)+3 ≤ K)
    (hLeft : S.periodFloor ≤ (P).sources.references.leftSource.d)
    (hRight : S.periodFloor ≤ (P).sources.references.rightSource.d)
    (hCov : (U).E.Covariant) (βₒ : (Fin g → Entry M) → V M)
    (hFrames : F = frame ((P).sources.plan T (U).E) T (U).E B.clocks.tests βₒ (U).contactOrigin)
    (hTable : ∀ ψ, ShiftTableProperty g (ObservedInner.table ψ) (β' ψ))
    (hCount : ∀ f s, ((U).S.rivals (U).A f s).card ≤ K)
    (hWitness : ∀ f s, (U).A.headFault f s → ∃ i, ((U).S.band i).Hit f s)
    (hGap : ∀ i, 5*(U).S.H+1 < ((U).S.band i).d) : (U).EarlyLaw (B.earlyAllow D₀) := by
  have hπ : 0 < π := by have := B.ell_pos; positivity
  have hLarge := B.restart_large
  have hLong : 60*π ≤ B.restart := by omega
  have hHead : 100*(B.clocks.lag+(D).head α+(P).lastOffset) < 66*B.restart := by
    have hw := (B.frontHead_le_stride hE).trans B.stride_le_width
    have hHead := B.head_ge
    have hLag := S.earlyEnd_nonneg.trans B.clocks.early_le_lag
    change B.clocks.lag+(D).head α ≤ π at hw
    omega
  have hFit : S.earlyEnd+max (S.rejectBound α:ℤ) (S.rejectBound α) ≤ B.restart-11*π := by
    have ht : (S.rejectBound α : ℤ) ≤ (D).adjustLength := by exact_mod_cast B.test_le_adjust
    have ha := B.adjust_room
    have hm := S.margin_pos
    have hI : S.earlyEnd ≤ π := B.early_lt_width
    rw [max_self]
    omega
  have hSizes := B.exclusionSizes hIndex β' F σ (S.rejectBound α) hLong hHead (small_seed_room (S := S) (α := α)) hFit hLeft hRight
  have hCounts := B.exclusionCounts hIndex β' F σ D₀ hD hE hEnough
  have hF := B.frameWindows hIndex β' F σ hLong
  have hSlope : 0 ≤ (P).sources.references.rightSlope := (P).referenceBands.slope_nonneg
  exact (U).earlyLaw_of_windows hF hSizes hCounts hCov hSlope hFrames
    (fun f k a => S.rejects_translate f k a) (fun f f' k he => S.rejects_congr he)
    (by have := S.floor_large; omega) (B.smallWindows hIndex β' F σ) hTable hCount hWitness hGap


end StarHeight.Params.EarlyScales.Concrete
