module

public import StarHeight.DeepVerify
public import StarHeight.ParamsDeepTests
public import StarHeight.ParamsVeto
public import StarHeight.DeepRequired

@[expose] public section

namespace StarHeight.Params.EarlyScales.Concrete

open OAI.GeneralizedStarHeight LocalMarkers RightRegular
open StarHeight.EpisodeOuter StarHeight.EpisodeTerminal StarHeight.DeepHead
open StarHeight.EarlyPlan StarHeight.EarlyState StarHeight.DeepPhysicalSeparation
open scoped Classical

variable {α M : Type*} [Fintype α] [Nonempty α] [Monoid M] [Fintype M]
  {g K r : ℕ} [NeZero g]
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j}
  {T : FreeMonoid α →* M} {E : ℤ} (B : Concrete S S.clockCorrection T E)

local notation "D" => B.clocks.terminalSizes
local notation "π" => ((2:ℤ)^r*B.ell)
local notation "U" => B.clocks.normalization B.phases E

set_option maxHeartbeats 1200000 in
/-- Interpret the sender's actual index in the concrete clock and
template tables, supplying the initial and continuing join tests. -/
theorem plans_of_send (hIndex : ∀ a, j a = a.2.1.j)
    (β : Shift M (Space M) (ZMod 2) g)
    (F : (ℤ → α) → ℤ → Frame M) (σ : List α → V M)
    (βₒ : (Fin g → Entry M) → V M) (hE : 0 ≤ E) {f v : ℤ → α} {s k : ℤ}
    {a : Space M × Memory M g K r} {i : Fin S.messageCount} :
    let Q := B.program hIndex β F σ
    let X := B.tests hIndex β F σ βₒ
    X.SendAt f v s k a i →
    let d := data Q.E f v s (Q.contactOrigin f s)
    MatchPlan Q.E f v s k ((X.positions v).offset i) X.scales.G d.base X.legal ∧
    ∃ V : VetoPlan Q.E f v s ((X.positions v).offset i) (Q.contactOrigin f s)
      S.indices B.referenceFields i (S.rejectBound α) B.trackingTolerance,
      V.rough ≤ X.scales.tolerance ∧ V.adjustmentMax ≤ X.adjustmentBounds := by
  intro Q X hSend d
  let v' : ShortStream α (D).spacing := ⟨v,(Q.E.seed_spec.mp hSend.2.2.2.1.seed).1⟩
  have hI : i ∈ S.indices := hSend.1
  have hPos : (X.positions v).offset i = B.offsets v'.template i := B.streamFields_offset v' i
  have hS := hSend.2.2.2.1
  rw [hPos] at hS
  have hDelta : ∀ z ∈ Q.Δ, |z| ≤ S.margin := by
    rintro z ⟨p,hp,q,hq,rfl⟩
    exact S.positions_diameter hp hq
  have hFields : X.positions v = B.fields v'.template := B.streamFields_of_short v'
  have hClk : d.clockCorrection = S.clockCorrection i := by
    have he := hSend.2.2.1.clock
    change (X.positions v).clockCorrection i = d.clockCorrection at he
    rw [hFields] at he
    exact he.symm
  have hRShift : d.roundShift = (B.referenceFields).roundShift i := by
    have he := hSend.2.2.1.shift
    change (X.positions v).roundShift i = d.roundShift at he
    rw [hFields] at he
    exact he.symm
  have hRResidue : d.roundResidue = (B.referenceFields).roundResidue i := by
    have he := hSend.2.2.1.residue
    change (X.positions v).roundResidue i = d.roundResidue at he
    rw [hFields] at he
    exact he.symm
  have hK : k = d.base + B.offsets v'.template i := by rw [← hPos]; exact hSend.2.1
  rw [hPos]
  refine ⟨B.matchPlan hE v' i hI hDelta hS hK hClk hRShift hRResidue,?_⟩
  let V := B.vetoPlan hE v' i hI hDelta hS hClk hRShift hRResidue
  refine ⟨V,?_,le_rfl⟩
  change B.roughTolerance ≤ B.trackingTolerance
  unfold roughTolerance baseVariation markerSpan trackingTolerance
  have hU := B.normalizationBound_nonneg
  have hP := B.clocks.placement.lastOffset_nonneg
  have hH := B.markerSpan_nonneg
  unfold markerSpan at hH
  have hm := S.margin_pos
  have hR : 0 ≤ (S.rejectBound α : ℤ) := by positivity
  omega

set_option maxHeartbeats 1400000 in
theorem verify_concrete_factor (hIndex : ∀ a, j a = a.2.1.j)
    (β : Shift M (Space M) (ZMod 2) g) (F : (ℤ → α) → ℤ → Frame M) (σ : List α → V M)
    (βₒ : (Fin g → Entry M) → V M) (hE : 0 ≤ E) {f : ℤ → α} {s b e : ℤ}
    {left right : Join α M g K r} {final : Bool} :
    let Q := B.program hIndex β F σ
    let X := B.tests hIndex β F σ βₒ
    ∀ (J : Program.DeepFactor X f s b left right final), X.Local →
      Q.run.Reach f e → Q.run.Reach f s → Q.clear f e s →
      b + (right.2.length : ℤ) ≤ e → (final = true → b = e ∧ right.2 = []) →
      Nonempty (Program.DeepVerified Q X e J) := by
  intro Q X J L hWhole hStart hClear hAvail hEnd
  obtain ⟨W,V,hRough,hAnchor⟩ := B.plans_of_send hIndex β F σ βₒ hE J.send
  have hπ : 0 < π := by have := B.ell_pos; positivity
  have hLong := B.restart_large
  have hWidth : Q.E.scale.width = π := by
    change ((2^r : ℕ) : ℤ)*B.ell = _
    push_cast
    rfl
  have hG : X.scales.G = 21*π := rfl
  have hLen : Q.E.scale.restartLength = B.restart := rfl
  have hFit : 2 * (X.terminal.adjustLength : ℤ) ≤ X.scales.G := by
    have hh := B.adjust_room
    have hm := S.margin_pos
    change 2 * ((D).adjustLength : ℤ) ≤ X.scales.G
    rw [hG]
    omega
  have hC : X.terminal.center s-s ≤ X.scales.G := by
    have hL := B.center_offset_bounds.2
    have hH := B.frontHead_le_stride hE
    have hP := B.stride_le_width
    change s+B.clocks.lag+(D).offset α-s ≤ X.scales.G
    rw [hG]
    omega
  have hClock : X.terminal.clock X.scales.N = 0 := by
    change B.clocks.final.clock B.restart = 0
    exact B.clocks.final.clock_of_dvd B.restart_clock
  have hN : X.terminal.scale.restartLength = X.padLength := B.restart_cast.symm
  have hNrm := DeepPhysical.sender_base_offset_bounds Q.geometry.bounds J.send.2.2.2.1
    (fun t ht => by
      have hh := (Q.contactOrigin_spec ht).2.1
      have hNear := B.normalization_room
      change |t-s| ≤ S.margin at hh
      change |t-s| + (U).bound ≤ ((2^r : ℕ) : ℤ)*B.ell
      push_cast
      omega)
  let d := data Q.E f J.senderPhase s (Q.contactOrigin f s)
  have hShift : X.normalizeShift J.senderPhase J.senderIndex ≤ Q.E.scale.width := by
    by_cases hm : d.row = .marked
    · let w : ShortStream α (D).spacing := ⟨J.senderPhase,(Q.E.seed_spec.mp J.send.2.2.2.1.seed).1⟩
      have hRow := J.send.2.2.1.row
      change (B.streamFields J.senderPhase).row J.senderIndex = d.row at hRow
      rw [B.streamFields_of_short w] at hRow
      have hCode : (S.messageCode J.senderIndex).row = .marked := hRow.trans hm
      change B.messageShift (S.messageCode J.senderIndex) J.senderPhase ≤ Q.E.scale.width
      unfold messageShift
      split
      · simp only [templateMessageShift,hCode,reduceCtorEq,ite_false]; rw [hWidth]; omega
      · rw [hWidth]; omega
    · exact (J.send.2.2.1.normalization hm).trans_le hNrm.1
  have hMarked (hm : (X.positions J.senderPhase).row J.senderIndex = .marked) :
      Q.E.normalize J.senderPhase s - 4*Q.E.scale.width ≤ d.base :=
    hNrm.2 (J.send.2.2.1.row.symm.trans hm)
  exact Q.verify_deep_factor X J L rfl hN (by rw [hG]; positivity)
    (by change X.scales.G < Q.E.scale.restartLength - 20*Q.E.scale.width; rw [hG,hLen,hWidth]; omega)
    hFit (by change (0:ℤ) ≤ S.compensationLimit; positivity)
    (fun u t => by
      change B.phases.Legal u t ↔ B.phases.Legal (shiftStream u t) 0
      simpa only [sub_self] using (B.phases.legal_shift u t t).symm)
    hWhole hStart hClear hAvail hEnd W V rfl hRough hClock
    (by change 21*Q.E.scale.width ≤ X.scales.G; rw [hG,hWidth])
    hC hAnchor hShift hMarked

end StarHeight.Params.EarlyScales.Concrete
