module

public import StarHeight.ParamsNumerical
public import StarHeight.ParamsWordSetup
public import StarHeight.ParamsEarlyReadLaw

/-! Assemble the physical parameter choices and the outer word schedule. -/

@[expose] public section

open OAI.GeneralizedStarHeight
open StarHeight.EpisodeOuter StarHeight.EpisodeTerminal
open scoped Classical

namespace StarHeight.Params.EarlyScales

variable {α M : Type*} [Fintype α] [Nonempty α] [Monoid M] [Fintype M]
  {g K r k : ℕ} [NeZero g]
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j} {ε : Fin k → ℤ}

namespace ClockLayout

variable (L : ClockLayout (α := α) S ε)

abbrev Value :=
  EpisodeClock.Vector (Tag M g S.outerMod)
    (EpisodeClock.BatchIndex (↥(clockTranslations S.positions L.time ε S.compensationLimit S.margin)))

def tests : ClockTests (Tag M g S.outerMod) L.Value :=
  ⟨L.spec.I,L.spec.J,L.spec.graph⟩

noncomputable def terminal
    (F : TemplatePhases α L.terminalSizes.spacing S.periodFloor (2^r))
    (δ : Template α L.terminalSizes.spacing → Template α L.terminalSizes.spacing → ℤ)
    (E : ℤ) (ell : ℕ) (N : ℤ) : Parameters α L.Value :=
  let P := L.placement
  let Q := L.normalization F E
  (P.terminalSizes (2^r) (by positivity)).withoutContacts α Q rfl P.placement.lag ell N
    L.final.clock L.spec.W (P.localFault) (TemplatePhases.adjustmentFn δ)

end ClockLayout

set_option maxHeartbeats 3000000 in
structure Concrete (S : EarlyScales C g (Fintype.card M) j) (ε : Fin k → ℤ)
    (T : FreeMonoid α →* M) (E : ℤ) where
  clocks : ClockLayout (α := α) S ε
  phases : TemplatePhases α clocks.terminalSizes.spacing S.periodFloor (2^r)
  legal_reject : ∀ c, S.periodFloor ≤ c.period → ∀ θ ∈ phases.legal c,
    S.rejects c.representative.val θ
  legal_early : ∀ c, S.periodFloor ≤ c.period → ∀ θ ∈ phases.legal c, ∀ a ∈ S.positions,
    ¬ (phases.standard c).isStandard (θ-a)
  legal_faults : ∀ c, S.periodFloor ≤ c.period → ∀ θ ∈ phases.legal c,
    ∀ t ∈ PhaseChecks S.positions (phases.trial c),
    ¬ clocks.placement.localFault c.representative.val (θ-phases.trial c+t)
  small : ∀ c, c.period < S.periodFloor → phases.trial c = 0 ∧ (phases.standard c).all = true
  adjust : Template α clocks.terminalSizes.spacing → Template α clocks.terminalSizes.spacing → ℤ
  adjust_range : ∀ c c', 0 ≤ adjust c c' ∧ adjust c c' ≤ S.compensationLimit
  adjust_safe : ∀ c c' v, v ∈ phases.disagreementLengths c c' →
    (∀ p ∈ S.positions, clocks.final.clock (v+(p+adjust c c')) ∉ clocks.spec.W) ∧
    ∀ i, clocks.final.clock (v+(clocks.time i+adjust c c')) ∉ clocks.spec.W ∧
      clocks.final.clock (v+(clocks.time i+ε i+adjust c c')) ∉ clocks.spec.W
  ell : ℕ
  restart : ℤ
  ellResidues : Fin k → ℤ
  offsets : Template α clocks.terminalSizes.spacing → Fin k → ℤ
  ell_pos : 0 < ell
  ell_coprime : ell.Coprime (2^r)
  ell_modulus : (ell : ℤ) ≡ 1 [ZMOD (2:ℤ)^r]
  ell_large : clocks.separationRadius phases E < (ell : ℤ)
  restart_clock : (clocks.final.period : ℤ) ∣ restart
  restart_modulus : ((2^r*ell : ℕ) : ℤ) ∣ restart
  restart_outer : (S.outerMod : ℤ) ∣ restart
  restart_periods : ∀ p : ℕ, 0 < p → p ≤ clocks.terminalSizes.spacing →
    ((p*(Fintype.card M).factorial : ℕ) : ℤ) ∣ restart
  offset_actual : ∀ c i, offsets c i ≡ clocks.time i [ZMOD (clocks.final.period : ℤ)] ∧
    offsets c i ≡ ellResidues i [ZMOD (ell : ℤ)] ∧
    offsets c i ≡ phases.trial c [ZMOD ((S.outerMod.lcm (c.period*(Fintype.card M).factorial) : ℕ) : ℤ)] ∧
    28*restart < 100*offsets c i ∧ 100*offsets c i < 30*restart
  offset_origin_separated : ∀ c i,
    ¬ EpisodeDeep.CloseMod restart (max E (100*((2:ℤ)^r*ell))) (offsets c i) ∧
    ¬ EpisodeDeep.CloseMod ell (clocks.separationRadius phases E) (offsets c i)
  offset_separated : ∀ c c' i j, i ≠ j →
    ¬ EpisodeDeep.CloseMod restart (max E (100*((2:ℤ)^r*ell))) (offsets c i-offsets c' j) ∧
    ¬ EpisodeDeep.CloseMod ell (clocks.separationRadius phases E) (offsets c i-offsets c' j)
  differences_separated : ∀ c c' a b i j i' j', i ≠ j → i' ≠ j' → (i,j) ≠ (i',j') →
    ¬ EpisodeDeep.CloseMod restart (max E (100*((2:ℤ)^r*ell))) ((offsets c i-offsets c' j)-(offsets a i'-offsets b j')) ∧
    ¬ EpisodeDeep.CloseMod ell (clocks.separationRadius phases E) ((offsets c i-offsets c' j)-(offsets a i'-offsets b j'))
  normalization_room : S.margin + (clocks.normalization phases E).bound + 1 ≤ (2:ℤ)^r*ell
  adjust_room : clocks.terminalSizes.adjustLength+2*S.margin ≤ (2:ℤ)^r*ell
  cut_room : clocks.lag+clocks.placement.lastOffset ≤ 19*((2:ℤ)^r*ell)
  search_room : clocks.lag+clocks.terminalSizes.head α ≤ restart-30*((2:ℤ)^r*ell)
  restart_large : 1000*((2:ℤ)^r*ell) < restart

set_option maxHeartbeats 800000 in
omit [Nonempty α] [NeZero g] in
theorem exists_concrete (S : EarlyScales C g (Fintype.card M) j) (ε : Fin k → ℤ)
    (T : FreeMonoid α →* M) (E : ℤ) (hE : 0 ≤ E) : Nonempty (Concrete S ε T E) := by
  obtain ⟨L⟩ := S.exists_clockLayout (α := α) ε
  let P := L.placement
  have hH : S.margin = P.placement.scales.H := rfl
  have hHmod : P.placement.scales.H < (P.placement.scales.B : ℤ) := by
    change S.margin < (S.outerMod : ℤ)
    have := S.outerMod_large
    have := S.margin_pos
    omega
  obtain ⟨F,hRej,hEarly,hSafe,hSmall⟩ := S.exists_phases P hH.le hHmod
  obtain ⟨δ,hδ,hδsafe⟩ := L.exists_adjustments F
  obtain ⟨ell,N,y,Y,hEll,hEllCop,hEllMod,hEllLarge,hNorm,hA,hCut,hHead,hBig,hn,hπ,hM,hPer,hCRT,hOrigin,hSep,hQuad⟩ :=
    L.exists_lengths F E hE
  exact ⟨⟨L,F,hRej,hEarly,hSafe,hSmall,δ,hδ,hδsafe,ell,N,y,Y,hEll,hEllCop,hEllMod,hEllLarge,hn,hπ,hM,hPer,hCRT,hOrigin,hSep,hQuad,
    hNorm,hA,hCut,hHead,hBig⟩⟩

set_option maxHeartbeats 800000 in
noncomputable def Concrete.outer {T : FreeMonoid α →* M} {E : ℤ} (B : Concrete S ε T E) :
    B.clocks.placement.sources.WordSetup T
      ((S.scheme B.clocks.placement (B.clocks.terminal B.phases B.adjust E B.ell B.restart)).terminal
        (B.clocks.terminal B.phases B.adjust E B.ell B.restart)) B.clocks.tests B.clocks.spec.radius := by
  let L := B.clocks
  let P := L.placement
  let F := B.phases
  let δ := B.adjust
  let ell := B.ell
  let N := B.restart
  have hH : S.margin = P.placement.scales.H := rfl
  have hEll := B.ell_pos
  have hNorm := B.normalization_room
  have hA := B.adjust_room
  have hCut := B.cut_room
  have hHead := B.search_room
  let Norm := L.normalization F E
  change S.margin+Norm.bound+1 ≤ (2:ℤ)^r*ell at hNorm
  change (L.terminalSizes.adjustLength : ℤ)+2*S.margin ≤ (2:ℤ)^r*ell at hA
  have hNorm₀ : 0 ≤ Norm.bound := by unfold Normalization.bound; have := Norm.lead_nonneg; positivity
  have hLg := L.lag_larger
  have hLag₀ : P.placement.earlyEnd+(P.terminalSizes (2^r) (by positivity)).adjustLength ≤ P.placement.lag := by
    change S.earlyEnd+L.terminalSizes.adjustLength ≤ L.lag
    have := S.margin_pos
    omega
  have hLag₁ : 6*P.placement.scales.H+1 ≤ P.placement.lag := by
    change 6*S.margin+1 ≤ L.lag
    have := S.margin_pos
    have := S.earlyEnd_nonneg
    have h : (0 : ℤ) ≤ L.terminalSizes.adjustLength := by positivity
    omega
  have hNrm : Norm.bound ≤ (2:ℤ)^r*ell := by
    have := S.margin_pos
    omega
  have hHπ : P.placement.scales.H ≤ (2:ℤ)^r*ell := by
    rw [←hH]
    omega
  have hAdj : (P.terminalSizes (2^r) (by positivity)).adjustLength ≤ (2:ℤ)^r*ell := by
    change (L.terminalSizes.adjustLength : ℤ) ≤ _
    have := S.margin_pos
    omega
  have hCard : P.placement.scales.monoidCard = Fintype.card M := rfl
  have hmod : (2:ℕ)^r ∣ P.placement.scales.B := S.outerMod_dvd
  have hBe : 0 < (2:ℕ)^r := by positivity
  have hEll' : (0 : ℤ) < ell := by exact_mod_cast hEll
  apply S.wordSetup P hBe Norm rfl ell N L.final.clock L.spec.W δ T L.tests L.spec.radius
    hH hCard hmod hEll' hNrm hHπ hLag₀ hLag₁ hHead hAdj hCut
  · exact L.spec.interior
  · intro j u z
    exact P.mainNet L.final.speed L.spec.radius L.final.main j u z
  · intro p hp hp' z
    exact P.placement.scales.leftRole.periodOffsets_net L.final.speed P.placement.leftCenter p
      (L.final.ordinary p hp hp') z
  · intro j u p hp hp' z
    have hl : p < L.final.scales.dA := hp'.trans (Nat.lt_succ_self _)
    exact (P.placement.scales.ordinaryRole α).periodOffsets_net L.final.speed _ p
      (L.final.ordinary p hp hl) z
  · intro u p hp hp' z
    exact (P.placement.scales.extraRole α).periodOffsets_net L.final.speed _ p
      (L.final.extra p hp hp') z

omit [Nonempty α] [NeZero g] in
/-- The physical construction starts from the finite data and chooses the
compact coordinates, the preliminary menus, and the remaining scales. -/
theorem exists_concrete_from_finite (j : EarlyPlan.Label M g K → Fin g) (ε : Fin k → ℤ)
    (T : FreeMonoid α →* M) (E : ℤ) (hE : 0 ≤ E) :
    ∃ (r : ℕ) (C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r)
      (S : EarlyScales C g (Fintype.card M) j), Nonempty (Concrete S ε T E) := by
  obtain ⟨r,⟨C⟩⟩ := EpisodeCompetition.compact_exists (EarlyPlan.Label M g K) K
  obtain ⟨S⟩ := exists_scales (C := C) (j := j) (m := Fintype.card M)
  exact ⟨r,C,S,exists_concrete S ε T E hE⟩

end StarHeight.Params.EarlyScales
