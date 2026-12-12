module

public import StarHeight.ParamsMessage
public import StarHeight.ParamsConcreteFront
public import StarHeight.ParamsConcreteEarly
public import StarHeight.AdvancedLate

@[expose] public section

namespace StarHeight.Params.EarlyScales.Concrete

open OAI.GeneralizedStarHeight LocalMarkers RightRegular
open EarlyPlan EpisodeTerminal EarlyState EpisodeOuter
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
local notation "U" => (B.program hIndex β' F σ)
local notation "π" => ((2:ℤ)^r*B.ell)

set_option maxHeartbeats 1400000 in
omit [NeZero g] [Nonempty α] in
/-- The concrete head message reads all of its rows and the heads of the
nearby origins which enter their selection comparisons. -/
theorem encodeWindows {s k : ℤ} (hRoom : s+B.frontHead+6*S.margin ≤ k) :
    (U).EncodeWindows S.messageRadius s k := by
  have hLag := B.clocks.lag_larger
  have hI := S.earlyEnd_nonneg
  have hAdj : (0:ℤ) ≤ (D).adjustLength := by positivity
  have hH := S.margin_pos
  have hHead := B.head_ge
  have hRad := S.messageRadius_eq
  refine ⟨(P).lastOffset_nonneg,?_,?_⟩
  · intro t ht
    rw [hRad] at ht
    obtain ⟨hT₀,hT₁⟩ := abs_le.mp ht
    change B.scheme.Visible B.terminalBase t s k
    exact S.scheme_visible P (by positivity) (B.clocks.normalization B.phases E) rfl B.ell B.restart
      B.clocks.final.clock B.clocks.spec.W (TemplatePhases.adjustmentFn B.adjust)
      rfl (by change s+6*S.margin+1 ≤ t+B.clocks.lag; omega)
      (by
        have hLagEq : (P).placement.lag = B.clocks.lag := rfl
        rw [hLagEq,B.clocks.terminalSizes_eq]
        have hFront : t+B.frontHead ≤ k := by omega
        unfold frontHead at hFront
        simpa only [add_assoc] using hFront)
  · intro f f' he t ht
    change |t-s| ≤ (S.messageRadius:ℤ)+2*S.margin at ht
    rw [hRad] at ht
    obtain ⟨hl,hr⟩ := abs_le.mp ht
    change (P).localFault f (t+B.clocks.lag) ↔ (P).localFault f' (t+B.clocks.lag)
    apply (P).localFault_congr (by omega) _ he
    unfold frontHead at hRoom
    omega

omit [Nonempty α] [NeZero g] in
theorem advanced_seed_overlap : ((U).E.searches.d:ℤ)^2+2*(U).S.H ≤ (U).E.searches.K := by
  change ((D).spacing:ℤ)^2+2*S.margin ≤ (D).seedLength
  have hRoom : 2*S.margin ≤ (P).lastOffset := by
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
    change 2*S.margin ≤ (P).placement.extraCenter g+(Q).extent α
    omega
  have h := (D).overlap
  change ((D).spacing:ℤ)^2+(P).lastOffset ≤ (D).seedLength at h
  omega

omit [NeZero g] [Nonempty α] in
theorem advanced_normalization_room (hE : 0 ≤ E) :
    3*(U).S.H+(U).E.normalizationBound ≤ (U).E.scale.width := by
  have h := B.ell_large
  have hPi := B.stride_le_width
  change 3*S.margin+(B.clocks.normalization B.phases E).bound ≤ ((2^r : ℕ):ℤ)*B.ell
  push_cast
  unfold ClockLayout.separationRadius at h
  have hI := S.earlyEnd_nonneg
  have hLag := hI.trans B.clocks.early_le_lag
  have hHead := B.head_nonneg
  have hOff := (P).lastOffset_nonneg
  have hA : (0:ℤ) ≤ (D).adjustLength := by positivity
  have hW := S.margin_pos
  have hn : 0 ≤ (B.clocks.normalization B.phases E).bound := by
    unfold Normalization.bound
    have := (B.clocks.normalization B.phases E).lead_nonneg
    positivity
  have hB : (0:ℤ) ≤ S.rejectBound α := by positivity
  omega

set_option maxHeartbeats 1500000 in
omit [Nonempty α] in
/-- At a scheduled deep cut the head message recovers the actual late target
on every retained normalized grid point. -/
theorem advancedAt (hE : 0 ≤ E) (βₒ : (Fin g → Entry M) → V M) (H : (U).E.Covariant)
    (v : ShortStream α (D).spacing) (i : Fin S.messageCount)
    {f : ℤ → α} {s k base q : ℤ} {legal : (ℤ → α) → ℤ → Prop} {Δ : Set ℤ} {middle : Bool}
    (hSend : DeepHead.Sender (U).E f v.val legal Δ (U).I s (B.offsets v.template i) ((U).contactOrigin f s) middle)
    (hc : (U).S.contact (U).A f s = none) (hK : k = (U).E.normalize v.val s+B.offsets v.template i)
    (hPayload : (S.messageCode i).head = (B.mail hIndex β' F σ βₒ).encode f v.val s k)
    (hQ : MarkerSearch.FirstAfter {x | f x ≠ v.val x} k q)
    (count : ℕ) (hBase : base = (U).E.normalize v.val s+(count:ℤ)*B.restart.toNat)
    (hLate : (U).E.scale.upper ((q-base)%(U).E.scale.modulus) ≤ q-base ∧ q-base < (U).E.scale.stop) :
    (U).AdvancedAt (B.mail hIndex β' F σ βₒ) (S.messageCode i) f v.val s base q := by
  let W := B.clocks.normalization B.phases E
  have hNorm : ∀ v s, (U).E.normalize v s = W.normalize v s := fun _ _ => rfl
  have hWidth : (U).E.scale.width = π := B.width_eq
  have hN : (U).E.scale.restartLength = B.restart := rfl
  have hL := B.restart_large
  have hUpper : 100*B.offsets v.template i < 30*B.restart := (B.offset_actual v.template i).2.2.2.2
  have hLower : 28*B.restart < 100*B.offsets v.template i := (B.offset_actual v.template i).2.2.2.1
  have hBound : (U).E.Bounds := (U).geometry.bounds
  have hNormBound := (hBound.normalization v.val s).1
  have hU : 3*(U).S.H+(U).E.normalizationBound ≤ π := by
    simpa only [hWidth] using B.advanced_normalization_room hIndex β' F σ hE
  have hU₀ : 0 ≤ (U).E.normalizationBound := hBound.bound_nonneg
  have hHead' := (B.frontHead_le_stride hE).trans B.stride_le_width
  have hHead : s+B.frontHead+6*S.margin ≤ k := by
    change 3*S.margin+(U).E.normalizationBound ≤ π at hU
    omega
  have hBefore : k ≤ q-(count:ℤ)*B.restart.toNat := by
    have he := (DeepActual.upper_ge_minimum hBound (q-base)).trans hLate.1
    rw [hN,hWidth] at he
    omega
  have hP : (v.template.period:ℤ) ∣ B.restart := by
    have h := B.restart_periods v.template.period v.template.period_pos v.template.period_lt.le
    have hp : (v.template.period:ℤ) ∣ ((v.template.period*(Fintype.card M).factorial:ℕ):ℤ) := by
      exact_mod_cast (dvd_mul_right v.template.period (Fintype.card M).factorial)
    exact hp.trans h
  have hCycle : (v.template.period:ℤ) ∣ (count:ℤ)*B.restart.toNat := by
    rw [B.restart_cast]
    exact hP.mul_left _
  have hClock : (U).E.clock ((U).E.normalize v.val s-s) = 0 := by
    have hd := normalization_clock_dvd W v.val s
    exact B.clocks.final.clock_of_dvd hd
  have hRadius : 3*(U).S.H ≤ S.messageRadius := by
    change 3*S.margin ≤ (S.messageRadius:ℤ)
    rw [S.messageRadius_eq]
    have := S.margin_pos
    omega
  have hSlots (a : ℤ) (ha : a ∈ (U).S.positions) : 0 ≤ a ∧ a ≤ (U).I := by
    have he := S.position_room ha
    have hI := B.program_early hIndex β' F σ
    change (U).I = S.earlyEnd at hI
    rw [hI]
    exact ⟨he.1.le,by omega⟩
  exact (U).advancedAt_of_sender W (P).sources B.clocks.tests βₒ H hNorm v (S.messageCode i)
    hSend hc hK hPayload hQ count hBase hCycle hClock hLate hBefore hRadius
    (B.encodeWindows hIndex β' F σ hHead) (B.advanced_seed_overlap hIndex β' F σ)
    (B.advanced_normalization_room hIndex β' F σ hE) hSlots


end StarHeight.Params.EarlyScales.Concrete
