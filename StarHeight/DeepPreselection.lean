module

public import StarHeight.DeepConcreteSend
public import StarHeight.DeepConcreteMiddle
public import StarHeight.DeepConcreteVerify

@[expose] public section

namespace StarHeight.Params.EarlyScales.Concrete

open OAI.GeneralizedStarHeight LocalMarkers RightRegular
open StarHeight.EpisodeOuter StarHeight.EpisodeTerminal StarHeight.EpisodeTerminal.Parameters
open StarHeight.DeepHead StarHeight.DeepStop StarHeight.DeepTracking StarHeight.DeepCross
open StarHeight.EarlyPlan StarHeight.EarlyState
open scoped Classical

variable {α M : Type*} [Fintype α] [Nonempty α] [Monoid M] [Fintype M]
  {g K r : ℕ} [NeZero g]
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j}
  {T : FreeMonoid α →* M} {E : ℤ} (B : Concrete S S.clockCorrection T E)

local notation "D" => B.clocks.terminalSizes
local notation "U" => B.clocks.normalization B.phases E
local notation "π" => ((2:ℤ)^r*B.ell)

set_option maxHeartbeats 2000000 in
omit [Nonempty α] in
/-- Select the head data and its finite message before applying the
clock exclusions to the physical copies. -/
theorem preselect_deep (hIndex : ∀ a, j a = a.2.1.j)
    (β : Shift M (Space M) (ZMod 2) g)
    (F : (ℤ → α) → ℤ → Frame M) (σ : List α → V M)
    (βₒ : (Fin g → Entry M) → V M) (hE : 0 ≤ E) {f : ℤ → α} {s e : ℤ}
    (input : Space M × Memory M g K r) (i₀ : Fin S.messageCount) :
    let Q := B.program hIndex β F σ
    let X := B.tests hIndex β F σ βₒ
    Q.run.Reach f e → Q.run.Reach f s → s < e → Q.NeedsDeep f s →
    ∃ (v : ShortStream α (D).spacing) (m : S.Address),
      |m.delta| ≤ S.margin ∧
      let d := data Q.E f v.val s (Q.contactOrigin f s)
      (∀ i, S.messageCode i = m → X.SendAt f v.val s (d.base+B.offsets v.template i) input i) ∧
      (∀ i, s < d.base+B.offsets v.template i ∧ d.base+B.offsets v.template i ≤ e) ∧
      (∀ q, MarkerSearch.FirstAfter {z | f z ≠ v.val z} (Q.E.center s) q →
        (∀ i, d.base+B.offsets v.template i+B.trackingDistance ≤ q) ∧
        ((Q.E.evaluate f s).regular = false ∨
          (d.row = .marked ∧ Q.E.scale.restartLength - 19*Q.E.scale.width ≤ q-d.base) ∨
          (m.middle = true ∧ 65*Q.E.scale.restartLength ≤ 100*(q-Q.E.normalize v.val s) ∧
            (Q.E.evaluate f s).regular = true))) := by
  intro Q X he hs hse hNeed
  obtain ⟨v,mid,hNo,hGood,hSeed,hAux,hMid,hClass⟩ := Q.needed_seed he hs hse hNeed
    (B.middle_head_good hIndex β F σ hE)
  let w : ShortStream α (D).spacing := ⟨v,(Q.E.seed_spec.mp hSeed).1⟩
  let data₀ := data Q.E f v s (Q.contactOrigin f s)
  let cut := fun i => data₀.base+B.offsets w.template i
  let last := (mismatch f v (Q.E.center s) e).getD e
  have hBounds : Q.E.Bounds := Q.geometry.bounds
  have hLen : Q.E.scale.restartLength = B.restart := rfl
  have hWidth : Q.E.scale.width = π := by
    change ((2^r : ℕ) : ℤ)*B.ell = _
    push_cast
    rfl
  have hPos : 0 < π := by have := B.ell_pos; positivity
  have hLong := B.restart_large
  have hG : B.trackingDistance = 21*π := rfl
  have hU := B.normalization_room
  have hm := S.margin_pos
  have hEnd := Boundaries.next_fits hBounds Q.long he hs hse
  have hEndLen := (Q.E.length_bounds hBounds f s).1
  have hNorm := hBounds.normalization v s
  have hNrm := B.normalizationBound_nonneg
  have hb : s-5*π ≤ data₀.base ∧ data₀.base ≤ s+π := by
    cases hC : Q.contactOrigin f s with
    | none =>
      dsimp only [data₀]
      rw [hC,data_plain]
      change s-(U).bound ≤ Q.E.normalize v s ∧ _ at hNorm
      dsimp only
      exact ⟨by omega,by omega⟩
    | some t =>
      obtain ⟨_,hNear,hCbase⟩ := Q.contactOrigin_spec hC
      have hB := hBounds.contact f s _ hCbase
      rw [hWidth] at hB
      dsimp only [data₀]
      rw [hC]
      cases ht : Q.E.η f t with
      | none =>
        rw [data_unmarked Q.E ht]
        have hh := hBounds.normalization v t
        change t-(U).bound ≤ Q.E.normalize v t ∧ _ at hh
        obtain ⟨hL,hR⟩ := abs_le.mp (show |t-s| ≤ S.margin from hNear)
        dsimp only
        omega
      | some m =>
        rw [data_marked Q.E ht]
        rw [EarlyEnds.headBase_marked ht] at hB
        exact hB
  have hRoom (q : ℤ) (hq : MarkerSearch.FirstAfter {z | f z ≠ v z} (Q.E.center s) q) :
      ∀ i, cut i+B.trackingDistance ≤ q := by
    intro i
    have hC := (B.offset_actual w.template i).2.2.2.2
    have hR := Q.classified_disagreement hNo hSeed hq hClass
    dsimp only at hR
    rcases hR with hR | ⟨_,hD⟩ | ⟨_,hM,_⟩
    · have hReach := (DeepActual.upper_ge_minimum hBounds _).trans
        (DeepPhysical.restart_threshold hBounds hNo hSeed hq hR)
      rw [hLen,hWidth] at hReach
      change s-(U).bound ≤ Q.E.normalize v s ∧ _ at hNorm
      dsimp only [cut]
      omega
    · rw [hLen,hWidth] at hD
      change B.restart-19*π ≤ q-data₀.base at hD
      dsimp only [cut]
      omega
    · rw [hLen] at hM
      change s-(U).bound ≤ Q.E.normalize v s ∧ _ at hNorm
      dsimp only [cut]
      omega
  have hTo : AgreesOn f w.val (Q.E.center s) last := by
    change AgreesOn f v (Q.E.center s) last
    unfold last
    cases hq : mismatch f v (Q.E.center s) e with
    | none => exact first_mismatch_before hq
    | some q => exact agrees_before_first (mismatch_found hq).1
  have hCovers (i : Fin S.messageCount) : cut i ≤ last := by
    have hC := (B.offset_actual w.template i).2.2.2.2
    unfold last
    cases hq : mismatch f v (Q.E.center s) e with
    | none =>
      change cut i ≤ e
      rw [hLen,hWidth] at hEndLen
      dsimp only [cut]
      omega
    | some q =>
      have hG₀ : 0 ≤ B.trackingDistance := by rw [hG]; positivity
      change cut i ≤ q
      exact (le_add_of_nonneg_right hG₀).trans (hRoom q (mismatch_found hq).1 i)
  have hMid' (hm : mid = true) :
      Q.contactOrigin f s = none ∧ Near Q.E v Q.Δ s ∧ AgreesOn f v (s+Q.I) last := by
    obtain ⟨hc,hn,⟨q,hq,hP⟩,hM⟩ := hMid hm
    have hh : (Q.E.evaluate f s).regular = true := hM.1.1
    obtain ⟨q',b,hq',hReg,hDis,hEnd',_⟩ := DeepKeep.unmarked_regular_data hNo hSeed hh
    have hEq := Option.some.inj (hq.symm.trans hDis)
    subst q'
    have hqB := DeepBounds.unmarked_endpoint_after hBounds hReg
    have hqE : q < e := hqB.trans_le (hEnd' ▸ hEnd)
    have hRead : mismatch f v (Q.E.center s) e = some q := by
      rw [first_mismatch_from_disagreement (mismatch_found hq').1,ite_eq_left hqE]
    refine ⟨hc,hn,?_⟩
    simpa only [last,hRead,Option.getD_some] using hP
  have hCen : Q.E.center s = s+B.clocks.lag+(D).offset α := rfl
  have hCenL := B.center_offset_bounds.1
  have hCenR := B.center_offset_bounds.2
  have hHC := B.frontHead_le_stride hE
  have hPi := B.stride_le_width
  have hI : Q.I = S.earlyEnd := by
    unfold Program.I
    change B.recordLayout.boundary (Fin.last g) = S.earlyEnd
    rw [B.recordLayout_boundary]
    rfl
  have hSq : ((D).spacing : ℤ)^2 ≤ π := by
    have h := (B.parameters).adjustMin
    have h₁ : ((D).spacing : ℤ)^2 ≤ (D).adjustLength := by exact_mod_cast h
    have h₂ := B.adjust_room
    omega
  have hCard : (Fintype.card M : ℤ)*w.template.period ≤ π := by
    have hd := mul_le_mul_of_nonneg_left (show (w.template.period : ℤ) ≤ (D).spacing by
      exact_mod_cast w.template.period_lt.le) (show (0 : ℤ) ≤ Fintype.card M by positivity)
    have h := B.adjust_room
    unfold TerminalSizes.adjustLength at h
    push_cast at h
    have he : (D).monoidCard = Fintype.card M := rfl
    rw [he] at h
    have hS := sq_nonneg ((D).spacing : ℤ)
    omega
  have hWindow (i : Fin S.messageCount) : ((D).spacing : ℤ)^2 ≤ cut i-Q.E.center s ∧
      s+Q.I ≤ cut i-(Fintype.card M : ℤ)*w.template.period ∧
      Q.E.center s ≤ cut i-(Fintype.card M : ℤ)*w.template.period := by
    have hOff := (B.offset_actual w.template i).2.2.2.1
    dsimp only [cut]
    rw [hCen,hI]
    exact ⟨by omega,by omega,by omega⟩
  obtain ⟨m,hm,hMidM,hSend⟩ := B.candidate_sends hIndex β F σ βₒ w input mid i₀
    (⟨by change s ≤ Q.E.center s; rw [hCen]; have := S.earlyEnd_nonneg; omega,le_rfl⟩) hTo
    hGood hNo hSeed hAux hMid' hCovers hWindow
  refine ⟨w,m,hm,hSend,?_,?_⟩
  · have hLast : last ≤ e := by
      unfold last
      cases hq : mismatch f v (Q.E.center s) e with
      | none => exact le_rfl
      | some q => exact (mismatch_found hq).2.le
    intro i
    have hLo := (B.offset_actual w.template i).2.2.2.1
    refine ⟨?_,(hCovers i).trans hLast⟩
    change s < data₀.base+B.offsets w.template i
    omega
  intro q hq
  exact ⟨hRoom q hq,hMidM.symm ▸ Q.classified_disagreement hNo hSeed hq hClass⟩

end StarHeight.Params.EarlyScales.Concrete
