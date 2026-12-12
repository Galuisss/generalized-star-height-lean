module

public import StarHeight.ParamsConcreteEarly
public import StarHeight.ParamsConcreteFront
public import StarHeight.EpisodeMiddleCorrection

@[expose] public section

namespace StarHeight.Params.EarlyScales.Concrete

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers RightRegular
open EpisodeOuter EarlyPlan EarlyState EpisodeTerminal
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
local notation "D" => B.clocks.terminalSizes
local notation "π" => ((2:ℤ)^r*B.ell)
local notation "U" => (B.program hIndex β' F σ)

set_option maxHeartbeats 1500000 in
omit [Nonempty α] in
theorem middle_sigma (hE : 0 ≤ E) (β : (Fin g → Entry M) → V M)
    (hβ : ∀ x, β (predictedCell x x) = 0) {f v : ℤ → α} {s q : ℤ}
    (hm : (U).middle f s) (hv : (U).E.seed f ((U).E.center s) = some v)
    (hq : ((U).E.evaluate f s).disagreement = some q) :
    sigma ((P).sources.plan T (U).E) T (U).E B.clocks.tests β f s ((U).E.normalize v s+40*(U).E.scale.width) =
      completedCorrection ((P).sources.plan T (U).E) T (U).E B.clocks.tests β f v ((U).E.normalize v s) q := by
  obtain ⟨hex,hη,w,q',hw,hq',hLate,_,he⟩ := hm
  have hwv := Option.some.inj (hw.symm.trans hv)
  have hqq := Option.some.inj (hq'.symm.trans hq)
  subst w q'
  let A := (U).E
  let s' := A.normalize v s
  let d := (A.evaluate f s).ending-tailWidth A
  have hI : (U).I = (P).sources.earlyEnd := B.program_early hIndex β' F σ
  rw [hI] at he
  have hW : A.scale.width = π := B.width_eq
  have hN : A.scale.restartLength = B.restart := rfl
  change 65*A.scale.restartLength ≤ 100*(q-s') at hLate
  rw [hN] at hLate
  have hπ : 0 < π := by have := B.ell_pos; positivity
  have hLarge := B.restart_large
  have hBase := (U).geometry.bounds.normalization v s
  have hlo : s-π ≤ s' := by
    change s-A.normalizationBound ≤ s' ∧ s' ≤ s at hBase
    have ht := B.normalization_room
    change S.margin+A.normalizationBound+1 ≤ π at ht
    have hm := S.margin_pos
    omega
  have hhi : s' ≤ s := hBase.2
  have hQ : s+35*π ≤ q := by change 65*B.restart ≤ 100*(q-s') at hLate; omega
  have hhead := (B.frontHead_le_stride hE).trans B.stride_le_width
  have hN₀ : 60*π ≤ B.restart := by omega
  have hWin := B.frameWindows hIndex β' F σ hN₀
  have hV : A.searches.Visible (s+(P).sources.earlyEnd) q (A.center s) := by
    exact (D).terminal_before_head (α := α) (s := s+B.clocks.lag)
      (by
        change s+S.earlyEnd ≤ s+B.clocks.lag+(D).outerHead+(D).span
        have h₁ := B.clocks.early_le_lag
        have h₂ := (D).outerHead_nonneg
        have h₃ := (D).span_nonneg
        omega)
      rfl (by unfold frontHead at hhead; omega)
  have hV' : A.searches.Visible s' q (A.center s') :=
    (D).terminal_before_head (α := α) (s := s'+B.clocks.lag)
      (by have := (D).outerHead_nonneg; have := (D).span_nonneg
          have := S.earlyEnd_nonneg.trans B.clocks.early_le_lag; omega)
      rfl (by unfold frontHead at hhead; omega)
  have hShort := (A.seed_spec.mp hv).1
  have hζ := (DeepPure.physical_terminal_returns hShort hV he).2
  have hLen := A.length_bounds (U).geometry.bounds f s
  have hCut := B.cut_room
  change B.restart-11*π ≤ (A.evaluate f s).ending-s ∧
    (A.evaluate f s).ending-s ≤ B.restart+4*π at hLen
  have hd₀ : s+19*π ≤ d := by dsimp [d,tailWidth]; rw [hN,hW]; omega
  have hd₁ : d ≤ s+34*π := by dsimp [d,tailWidth]; rw [hN,hW]; omega
  have hOuter (t : ℤ) (ht : t ≤ s) : t+(P).placement.lag+(P).lastOffset ≤ d := by
    change t+B.clocks.lag+(P).lastOffset ≤ d
    omega
  have hClock : A.clock (s'-s) = 0 := by
    change B.clocks.final.clock (s'-s) = 0
    exact B.clocks.final.clock_of_dvd (normalization_clock_dvd (B.clocks.normalization B.phases E) v s)
  exact middle_completion_actual hWin.modulus (U).geometry.bounds hShort he (hWin.standard v s)
    hClock hη hζ hv hq hex.1 hV'
    ((P).suffixWindows A le_rfl B.patch_fits (hOuter s le_rfl))
    ((P).suffixWindows A le_rfl B.patch_fits (hOuter s' hhi))
    ((P).anchorOrder (hOuter s le_rfl)) ((P).anchorOrder (hOuter s' hhi))
    (by change d ≤ q; omega) hβ

end StarHeight.Params.EarlyScales.Concrete
