module

public import StarHeight.ParamsEarlyLaw

@[expose] public section

namespace StarHeight.Params.EarlyScales.Concrete

open OAI.GeneralizedStarHeight RightRegular
open EpisodeOuter EpisodeLocal EarlyPlan EarlyState EpisodeTerminal
open scoped Classical

variable {α M : Type*} [Fintype α] [Nonempty α] [Monoid M] [Fintype M]
  {g K r : ℕ} [NeZero g]
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j} {T : FreeMonoid α →* M} {E : ℤ}
  (B : Concrete S S.clockCorrection T E)

local notation "P" => B.clocks.placement
local notation "Q" => B.clocks.placement.placement.scales
local notation "D" => B.clocks.terminalSizes

omit [Nonempty α] [NeZero g] in
theorem headWitness (f : ℤ → α) (s : ℤ) (hf : B.terminalBase.headFault f s) :
    ∃ i, (B.scheme.band i).Hit f s := by
  have hB : (0:ℤ) < (Q).B := by exact_mod_cast (Q).B_pos
  exact (P).referenceBands.witness B.terminalBase hB (P).lastOffset_nonneg (fun h => h) hf

omit [Nonempty α] [NeZero g] in
theorem bandGap (i : Fin 3) : 5*B.scheme.H+1 < (B.scheme.band i).d := by
  have hLeft : 5*S.margin+1 < (Q).dA := (Q).dA_large
  have hRight : 5*S.margin+1 < ((Q).extra α).spacing := by
    have he := ((Q).extra α).spacing_eq
    have h₀ := ((Q).extra α).leftMax_nonneg
    have h₁ := ((Q).extra α).span_nonneg
    have h₂ : (0:ℤ) ≤ ((Q).extra α).preliminary := by positivity
    have hH := S.margin_pos
    have hEq : ((Q).extra α).H = S.margin := rfl
    rw [hEq] at he
    omega
  have hTerminal : 5*S.margin+1 < (D).spacing := by
    have he := (D).spacing_eq
    have hH := S.margin_pos
    have hS := (D).span_nonneg
    have hB : (0:ℤ) ≤ ((D).Be : ℤ)*(D).slope := by have := (D).slope_pos; positivity
    have hD : (D).H = S.margin := rfl
    rw [hD] at he
    omega
  fin_cases i
  · exact hTerminal
  · exact hLeft
  · exact hRight

omit [Nonempty α] [NeZero g] in
theorem displacement_in_margin {a : ℤ} (ha : a ∈ B.scheme.displacements) : |a| ≤ S.margin := by
  obtain ⟨_,b,hb,c,hc,d,hd,e,he,ha⟩ := Finset.mem_filter.mp ha
  have h₁ := S.position_room hb
  have h₂ := S.position_room hc
  have h₃ := S.position_room hd
  have h₄ := S.position_room he
  have hM : S.earlyEnd ≤ S.margin := by
    unfold EarlyScales.margin
    have := S.earlyEnd_nonneg
    have := S.menu.size_nonneg
    have := C.hp
    omega
  exact abs_le.mpr ⟨by omega,by omega⟩

set_option maxHeartbeats 1600000 in
omit [Nonempty α] [NeZero g] in
theorem clock_on_displacements (s q : ℤ) :
    (B.scheme.displacements.filter fun i =>
      B.terminalBase.clock (q-((s+i)+B.terminalBase.lag)) ∈ B.terminalBase.badClock).card ≤
      128*EpisodeClock.netSize := by
  let A := clockTranslations S.positions B.clocks.time S.clockCorrection S.compensationLimit S.margin
  let X := B.scheme.displacements.filter fun i =>
    B.terminalBase.clock (q-((s+i)+B.terminalBase.lag)) ∈ B.terminalBase.badClock
  have hc := B.clocks.final.translate_count (q-s-B.clocks.lag)
  have hSub : X.image (fun i : ℤ => -i) ⊆ A.filter (fun i =>
      B.clocks.final.clock (q-s-B.clocks.lag+i) ∈ B.clocks.spec.W) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    simp only [X,Finset.mem_filter] at hx
    obtain ⟨hD,hBad⟩ := hx
    simp only [Finset.mem_filter]
    refine ⟨?_,?_⟩
    · have hb := abs_le.mp (B.displacement_in_margin hD)
      have hi : -x ∈ Finset.Icc (-S.margin) S.margin := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hi)
    · change B.clocks.final.clock (q-((s+x)+B.clocks.lag)) ∈ B.clocks.spec.W at hBad
      rw [show q-s-B.clocks.lag+-x = q-((s+x)+B.clocks.lag) by ring]
      exact hBad
  have ht := (Finset.card_le_card hSub).trans hc
  rwa [Finset.card_image_of_injective X neg_injective] at ht

omit [Nonempty α] [NeZero g] in
theorem local_on_displacements (f : ℤ → α) (s : ℤ) :
    (B.scheme.displacements.filter fun i => B.terminalBase.localFault f ((s+i)+B.terminalBase.lag)).card ≤
      localFaultBudget g := by
  have hB : (0:ℤ) < (Q).B := by exact_mod_cast (Q).B_pos
  have hDiv : (2:ℤ)^r ∣ ((Q).B:ℤ) := by exact_mod_cast S.outerMod_dvd
  have h := EpisodeLocal.card_faults B.scheme.displacements ((P).sources.references.references f)
    (fun j => ((P).sources.ordinary j).window f) ((P).sources.extra.window f)
    (t := s+B.clocks.lag) id hB (Q).H_nonneg ((P).placement.reference_spacing α g f)
    (fun j => (P).placement.ordinary_window_spacing α g j f) ((P).placement.extra_window_spacing α g f)
    (fun i hi => B.displacement_in_margin hi) (fun i hi j hj hne he =>
      B.scheme.displacement_mod hi hj hne ((show i ≡ j [ZMOD ((Q).B:ℤ)] from he).of_dvd hDiv))
  refine (Finset.card_le_card ?_).trans h
  intro i hi
  simp only [Finset.mem_filter,id_eq] at hi ⊢
  refine ⟨hi.1,?_⟩
  rw [add_right_comm s B.clocks.lag]
  exact hi.2

omit [Nonempty α] [NeZero g] in
theorem large_span : 4*S.margin ≤ (P).lastOffset := by
  have hSpan := (Q).mainSpan_le α
  have hLarge := S.outerMod_large
  have hA : (S.outerMod:ℤ) ≤ (Q).mainSpan := by
    change (S.outerMod:ℤ) ≤ (S.outerMod:ℤ)*(Q).meshMain
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast (Q).main_pos)
  have hO := (P).roleCenter_ge .extra
  have hG := (P).gap_large
  have he := (Q).extent_nonneg α
  change (P).placement.gap ≤ (P).placement.extraCenter g at hO
  change 2*(Q).extent α < (P).placement.gap at hG
  change 4*S.margin ≤ (P).placement.extraCenter g+(Q).extent α
  omega

set_option maxHeartbeats 1400000 in
omit [Nonempty α] [NeZero g] in
theorem rivals_bound (hE : 0 ≤ E)
    (hK : localFaultBudget g+8+4*(128*EpisodeClock.netSize) ≤ K) (f : ℤ → α) (s : ℤ) :
    (B.scheme.rivals B.terminalBase f s).card ≤ K := by
  let U := B.clocks.normalization B.phases E
  have hb : ((D).Be : ℤ) = (2:ℤ)^r := by change ((2^r : ℕ):ℤ) = _; simp
  have hH : (D).H = S.margin := rfl
  have hSpan : (D).span = (P).lastOffset := rfl
  have hLag := S.earlyEnd_nonneg.trans B.clocks.early_le_lag
  have hS := B.head_nonneg
  have hWd := (P).lastOffset_nonneg
  have hAdj : (0 : ℤ) ≤ (D).adjustLength := by positivity
  have hM := S.margin_pos
  have hTest : (0 : ℤ) ≤ S.rejectBound α := by positivity
  have hU : 0 ≤ U.bound := by unfold Normalization.bound; have := U.lead_nonneg; positivity
  have hFine := B.ell_large
  change B.clocks.separationRadius B.phases E < (B.ell:ℤ) at hFine
  unfold ClockLayout.separationRadius at hFine
  have hBd : B.parameters.Bounds := (B.matchBounds).bounds
  apply B.scheme.sparse B.terminalBase f s hBd (128*EpisodeClock.netSize) (localFaultBudget g) hK
  · exact hb
  · exact hWd
  · change 4*S.margin+2*(P).lastOffset < (D).slope
    unfold TerminalSizes.slope
    rw [hH,hSpan]
    omega
  · change 4*S.margin+((D).Be-1:ℤ)*(D).slope+2*(P).lastOffset < (D).spacing
    have hd := (D).spacing_eq
    have hSpan₀ := (D).span_nonneg
    have hS₀ := (D).slope_pos
    have hP : 0 ≤ ((D).Be : ℤ)*(D).slope := by positivity
    rw [sub_mul,one_mul]
    rw [hH,hSpan] at hd
    omega
  · change ((D).spacing:ℤ)^2+4*S.margin ≤ (D).seedLength
    have hh := (D).overlap
    rw [hSpan] at hh
    have hl := B.large_span
    omega
  · change 4*S.margin+2*U.bound+2*((P).lastOffset+U.bound) < B.ell
    change 1000*(E+U.bound+B.clocks.lag+(D).head α+10*S.margin+
        (P).lastOffset+(D).adjustLength+S.rejectBound α+1) < (B.ell:ℤ) at hFine
    omega
  · change (((2^r : ℕ) : ℤ)*B.ell) ∣ B.restart
    exact_mod_cast B.restart_modulus
  · intro v s
    exact U.normalize_dvd v s
  · exact B.clock_on_displacements s
  · exact B.local_on_displacements f s


omit [Nonempty α] [NeZero g] in
theorem floor_le_references : S.periodFloor ≤ (P).sources.references.leftSource.d ∧
    S.periodFloor ≤ (P).sources.references.rightSource.d := by
  have hA : (S.periodFloor : ℤ) ≤ (Q).dA := by
    exact_mod_cast B.floor_le_ordinary.trans (Nat.le_succ _)
  have hS : 0 ≤ (Q).rightSlope α := (P).referenceBands.slope_nonneg
  have heq : (((Q).extra α).preliminary : ℤ) =
      ((Q).B:ℤ)*(Q).rightSlope α+(Q).rightSpan α+(Q).dA+(Q).preliminary+1 := by
    change (((((Q).B:ℤ)*(Q).rightSlope α+(Q).rightSpan α+(Q).dA+(Q).preliminary+1).toNat : ℕ):ℤ) = _
    have := (Q).rightSpan_nonneg α
    exact Int.toNat_of_nonneg (by positivity)
  have hB : (S.periodFloor : ℤ) ≤ ((Q).extra α).spacing := by
    have he := ((Q).extra α).spacing_eq
    have hl := ((Q).extra α).leftMax_nonneg
    have hm := ((Q).extra α).H_nonneg
    have hs := ((Q).extra α).span_nonneg
    have hr := (Q).rightSpan_nonneg α
    have hP : (0:ℤ) ≤ ((Q).B:ℤ)*(Q).rightSlope α := mul_nonneg (by positivity) hS
    have hN : (0:ℤ) ≤ (Q).preliminary := by positivity
    omega
  exact ⟨by exact_mod_cast hA,by exact_mod_cast hB⟩

variable (hIndex : ∀ a, j a = a.2.1.j) (β' : EarlyState.Shift M (EarlyState.Space M) (ZMod 2) g)
  (F : (ℤ → α) → ℤ → Frame M) (σ : List α → V M)

local notation "U" => (B.program hIndex β' F σ)

theorem earlyLaw_of_budget (hE : 0 ≤ E)
    (hK : localFaultBudget g+8+4*(128*EpisodeClock.netSize) ≤ K)
    (D₀ : ℤ) (hD : D₀ ≤ B.trackingTolerance)
    (hCov : (U).E.Covariant) (βₒ : (Fin g → Entry M) → V M)
    (hFrames : F = frame ((P).sources.plan T (U).E) T (U).E B.clocks.tests βₒ (U).contactOrigin)
    (hTable : ∀ ψ, ShiftTableProperty g (ObservedInner.table ψ) (β' ψ)) : (U).EarlyLaw (B.earlyAllow D₀) := by
  have hEnough : 2*(128*EpisodeClock.netSize)+3 ≤ K := by omega
  exact B.earlyLaw hIndex β' F σ D₀ hD hE hEnough B.floor_le_references.1 B.floor_le_references.2
    hCov βₒ hFrames hTable (B.rivals_bound hE hK) B.headWitness B.bandGap


end StarHeight.Params.EarlyScales.Concrete
