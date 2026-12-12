module

public import StarHeight.ParamsMessage
public import StarHeight.ParamsConcreteFront
public import StarHeight.ParamsDeepClockLoss

/-! Concrete scales, observation bounds, and exclusion budgets for the deep receiver. -/

@[expose] public section

open OAI.GeneralizedStarHeight
open StarHeight.EpisodeDeep StarHeight.DeepFilter StarHeight.DeepIndexCoverage
open scoped Classical

namespace StarHeight.Params.EarlyScales.Concrete

variable {α M : Type*} [Fintype α] [Monoid M] [Fintype M]
  {g K r : ℕ}
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j}
  {T : FreeMonoid α →* M} {E : ℤ} (B : Concrete S S.clockCorrection T E)

local notation "P" => B.clocks.placement
local notation "D" => B.clocks.terminalSizes
local notation "π" => ((2:ℤ)^r*B.ell)
local notation "A" => B.parameters
local notation "U" => (B.clocks.normalization B.phases E)

noncomputable def deepScales : Scales :=
  ⟨B.restart,B.ell,B.trackingDistance,B.trackingTolerance,B.clocks.lag⟩

theorem deep_tolerance_sub (hE : 0 ≤ E) :
    2*B.trackingTolerance+S.margin ≤ B.clocks.separationRadius B.phases E := by
  unfold trackingTolerance ClockLayout.separationRadius frontHead
  have hU : 0 ≤ (U).bound := by
    unfold Normalization.bound
    have := (U).lead_nonneg
    positivity
  have hL := S.earlyEnd_nonneg.trans B.clocks.early_le_lag
  have hH := B.head_nonneg
  have hA : (0 : ℤ) ≤ (D).adjustLength := by positivity
  have hR : (0 : ℤ) ≤ S.rejectBound α := by positivity
  have hS := (P).lastOffset_nonneg
  have hM := S.margin_pos
  omega

theorem deep_observation_anchors (f v : ℤ → α) (k e : ℤ)
    (a : ℤ) (ha : a ∈ (observe (A) f v k e S.compensationLimit).anchors) :
    0 ≤ a-(observe (A) f v k e S.compensationLimit).position ∧
      a-(observe (A) f v k e S.compensationLimit).position ≤ S.compensationLimit := by
  let p := (EpisodeTerminal.Parameters.mismatch f v k e).getD e
  change a ∈ (if p + (A).adjustLength ≤ e then {(A).adjustedAnchor f v p} else
    Finset.Icc p (p+S.compensationLimit)) at ha
  change 0 ≤ a-p ∧ a-p ≤ S.compensationLimit
  split_ifs at ha
  · obtain rfl := Finset.mem_singleton.mp ha
    exact B.adjustment_bound f v p
  · have he := Finset.mem_Icc.mp ha
    omega

theorem find_message_index (hE : 0 ≤ E) (v : ShortStream α (D).spacing)
    (m : S.Address) (hm : |m.delta| ≤ S.margin) (base : ℤ) (O : Observation)
    (hAnchor : ∀ a ∈ O.anchors, 0 ≤ a-O.position ∧ a-O.position ≤ S.compensationLimit)
    (hTrue : ∀ i, S.messageCode i = m → Retains B.deepScales (A).clock (A).badClock
      (B.fields v.template) (base+B.offsets v.template i) O i) :
    ∃ i ∈ S.indices, S.messageCode i = m ∧
      Decodes B.deepScales (A).clock (A).badClock (B.fields v.template) S.indices S.positions
        (base+B.offsets v.template i) O i := by
  obtain ⟨copies,hCard,hSub,hCopy⟩ := S.active_message_copies m hm
  let V := B.fields v.template
  have hCore (i : Fin S.messageCount) : V.offset i ≡ B.clocks.time i [ZMOD (B.clocks.final.period : ℤ)] :=
    (B.offset_actual v.template i).1
  have hNsep : 4*B.trackingDistance+S.margin ≤ max E (100*π) := by
    have hπ : (B.ell : ℤ) ≤ π := B.stride_le_width
    have hm := B.ell_large
    have hE' : 0 ≤ B.clocks.separationRadius B.phases E := by
      unfold ClockLayout.separationRadius
      have hL := S.earlyEnd_nonneg.trans B.clocks.early_le_lag
      have hH := B.head_nonneg
      have hU : 0 ≤ (U).bound := by unfold Normalization.bound; have := (U).lead_nonneg; positivity
      have hR := (P).lastOffset_nonneg
      have hA := S.margin_pos
      positivity
    have hs : S.margin ≤ B.clocks.separationRadius B.phases E := by
      unfold ClockLayout.separationRadius
      have hL := S.earlyEnd_nonneg.trans B.clocks.early_le_lag
      have hH := B.head_nonneg
      have hU : 0 ≤ (U).bound := by unfold Normalization.bound; have := (U).lead_nonneg; positivity
      have hR := (P).lastOffset_nonneg
      have hA := S.margin_pos
      have ha : (0 : ℤ) ≤ (D).adjustLength := by positivity
      have hb : (0 : ℤ) ≤ S.rejectBound α := by positivity
      omega
    have h := le_max_right E (100*π)
    unfold trackingDistance
    omega
  have hG : 0 ≤ B.trackingDistance := by unfold trackingDistance; positivity
  have hD : 0 ≤ B.trackingTolerance := by
    unfold trackingTolerance frontHead
    have hL := S.earlyEnd_nonneg.trans B.clocks.early_le_lag
    have hH := B.head_nonneg
    have hU : 0 ≤ (U).bound := by unfold Normalization.bound; have := (U).lead_nonneg; positivity
    have hR := (P).lastOffset_nonneg
    have hA := S.margin_pos
    positivity
  have hM := S.margin_pos
  have hRadius := B.deep_tolerance_sub hE
  have hpair {a b : Fin S.messageCount × Fin S.messageCount}
      (ha : a ∈ competitors copies S.indices) (hb : b ∈ competitors copies S.indices) (hne : a ≠ b) :=
    B.differences_separated v.template v.template v.template v.template a.2 a.1 b.2 b.1
      (Ne.symm (ClockLayout.competitor_ne ha)) (Ne.symm (ClockLayout.competitor_ne hb))
      (fun h => hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
  obtain ⟨i,hi,hDecode⟩ := find_unambiguous_index B.deepScales (A).clock (A).badClock V copies S.indices
    S.positions base O hSub (128*EpisodeClock.netSize) (128*EpisodeClock.netSize)
    (width := S.margin) (fun _ hp _ hq => S.positions_diameter hp hq)
    (fun a ha b hb hne h => (hpair ha hb hne).1 (h.mono (by change 2*B.trackingDistance ≤ _; omega)))
    (fun a ha b hb hne h => (hpair ha hb hne).2 (h.mono (by change 2*B.trackingTolerance ≤ _; omega)))
    (B.clocks.bad_pair_budget B.deepScales V (fun _ => rfl) hCore copies S.indices base O hAnchor)
    (fun a _ b _ hne h => (B.offset_separated v.template v.template b a hne.symm).1
      (by
        have hN' : 2*(2*B.deepScales.G)+S.margin ≤ max E (100*π) := by
          change 2*(2*B.trackingDistance)+S.margin ≤ _
          omega
        change CloseMod B.restart (2*(2*B.deepScales.G)+S.margin)
          (-B.offsets v.template a - -B.offsets v.template b) at h
        rw [show -B.offsets v.template a - -B.offsets v.template b =
          B.offsets v.template b-B.offsets v.template a by ring] at h
        exact h.mono hN'))
    (fun a _ b _ hne h => (B.offset_separated v.template v.template b a hne.symm).2
      (by
        change CloseMod B.ell (2*B.trackingTolerance+S.margin)
          (-B.offsets v.template a - -B.offsets v.template b) at h
        rw [show -B.offsets v.template a - -B.offsets v.template b =
          B.offsets v.template b-B.offsets v.template a by ring] at h
        exact h.mono hRadius))
    (B.clocks.bad_early_budget B.deepScales V hCore copies base O hAnchor)
    (fun i hi => hTrue i (hCopy i hi)) (by rw [hCard]; decide)
  exact ⟨i,hDecode.1,hCopy i hi,hDecode⟩

end StarHeight.Params.EarlyScales.Concrete
