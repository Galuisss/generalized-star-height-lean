module

public import StarHeight.DeepConcreteVerify
public import StarHeight.DeepIndexSelect
public import StarHeight.DeepPickedCover
public import StarHeight.ParamsFinish

@[expose] public section

namespace StarHeight.Params.EarlyScales.Concrete.Valid

open OAI.GeneralizedStarHeight LocalMarkers WordIntervals
open StarHeight.EpisodeTerminal StarHeight.EpisodeTerminal.Parameters
open StarHeight.EarlyPlan StarHeight.EarlyState
open StarHeight.DeepHead StarHeight.DeepStop StarHeight.DeepFilter StarHeight.DeepTracking StarHeight.DeepCross
open StarHeight.DeepPhysicalSeparation
open scoped Classical

variable {α M : Type*} [Fintype α] [Monoid M] [Fintype M] [Nonempty α]
  {g K r : ℕ} [NeZero g]
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j}
  {T : FreeMonoid α →* M} {E : ℤ} {B : Concrete S S.clockCorrection T E} (V : B.Valid)

local notation "P" => V.program
local notation "X" => V.tests
local notation "D" => B.clocks.terminalSizes
local notation "π" => ((2:ℤ)^r*B.ell)
local notation "U" => B.clocks.normalization B.phases E
local notation "J" => EarlyPlan.Join α M g K r

set_option maxHeartbeats 2400000 in
theorem disagreement_cover {f : ℤ → α} {s e q : ℤ} {left : J}
    (v : ShortStream α (D).spacing) (m : S.Address) (hm : |m.delta| ≤ S.margin)
    (hs : (P).run.Reach f s) (he : (P).run.Reach f e) (hse : s < e)
    (hq : MarkerSearch.FirstAfter {z | f z ≠ v.val z} ((P).E.center s) q) (hqEnd : q < e)
    (hLeft : Program.promised X f e s left.2)
    (hSend : ∀ i, S.messageCode i = m → (X).SendAt f v.val s
      ((data (P).E f v.val s ((P).contactOrigin f s)).base+B.offsets v.template i) left.1 i)
    (hCuts : ∀ i, let k := (data (P).E f v.val s ((P).contactOrigin f s)).base+B.offsets v.template i
      s<k ∧ k≤e)
    (hRoom : ∀ i, (data (P).E f v.val s ((P).contactOrigin f s)).base+B.offsets v.template i+
      B.trackingDistance ≤ q)
    (hClass : ((P).E.evaluate f s).regular = false ∨
      ((data (P).E f v.val s ((P).contactOrigin f s)).row = .marked ∧
        (P).E.scale.restartLength - 19*(P).E.scale.width ≤
          q-(data (P).E f v.val s ((P).contactOrigin f s)).base) ∨
      (m.middle = true ∧ 65*(P).E.scale.restartLength ≤ 100*(q-(P).E.normalize v.val s) ∧
        ((P).E.evaluate f s).regular = true))
    (hFollowing : ∀ t, t ≤ q → q-t ≤ (X).scales.G → ¬ ShortAbsorb (X).terminal f t →
      (P).run.Reach f t → ∀ state : Space M × Memory M g K r, ∃ w, w ∈ (X).send (state,[]) ∧
        w <+: piece f t e ∧ (X).promiseMin ≤ w.length) :
    ∃ (b : ℤ) (right : J) (kind : Kind), s<b ∧ b≤e ∧ b+(right.2.length : ℤ)≤e ∧
      Program.promised X f e b right.2 ∧ (b=e → right.2=[]) ∧
      (kind=.nextSender → ¬ ShortAbsorb (X).terminal f b) ∧
      (right.2≠[] ↔ kind=.nextSender) ∧ (kind≠.nextSender → right.1.2=none) ∧
      Nonempty (Program.DeepCover X f s b left right (decide (b=e))) := by
  let A := (P).E
  let d := data A f v.val s ((P).contactOrigin f s)
  let off := B.offsets v.template
  let cut := fun i => d.base+off i
  let G := B.trackingDistance
  have H : A.Bounds := (P).geometry.bounds
  have hW : A.scale.width = π := B.width_eq
  have hN : A.scale.restartLength = B.restart := rfl
  have hG : G = 21*π := rfl
  have hp : 0 < π := by have := B.ell_pos; positivity
  have hLarge := B.restart_large
  have hClock : A.clock A.scale.restartLength = 0 := B.clocks.final.clock_of_dvd B.restart_clock
  have hScales : B.deepScales = ⟨A.scale.restartLength,A.scale.stride,G,B.trackingTolerance,A.lag⟩ := rfl
  have hWhole : Boundaries A f s e := Boundaries.drop_prefix H (P).long he hs hse.le
  have hOff (i : Fin S.messageCount) : ((X).positions v.val).offset i = off i :=
    B.streamFields_offset v i
  have hNear (t : ℤ) (ht : (P).contactOrigin f s = some t) :
      |t-s|+A.normalizationBound ≤ A.scale.width := by
    have hb := (Program.contactOrigin_spec (P) ht).2.1
    have hR := B.normalization_room
    change |t-s| ≤ S.margin at hb
    change |t-s|+(U).bound ≤ _
    rw [hW]
    omega
  have hSizes (i : Fin S.messageCount) :
      0 ≤ off i ∧ off i+G < A.scale.restartLength-11*A.scale.width := by
    obtain ⟨hl,hu⟩ := (B.offset_actual v.template i).2.2.2
    change 28*B.restart < 100*off i at hl
    change 100*off i < 30*B.restart at hu
    rw [hN,hW,hG]
    exact ⟨by omega,by omega⟩
  let M₀ := S.rejectBound α
  have hPlans (i : Fin S.messageCount) (hi : S.messageCode i = m) :
      ∃ W : MatchPlan A f v.val s (cut i) (off i) G d.base (X).legal,
      ∃ Q : VetoPlan A f v.val s (off i) ((P).contactOrigin f s)
        S.indices B.referenceFields i M₀ B.trackingTolerance,
        Q.rough ≤ B.trackingTolerance ∧ Q.adjustmentMax ≤ (X).adjustmentBounds := by
    obtain ⟨W,Q,hR,hA⟩ := B.plans_of_send V.index V.β' V.F V.σ V.β V.hE (hSend i hi)
    revert hA hR Q W
    rw [hOff]
    intro W Q hR hA
    exact ⟨W,Q,hR,hA⟩
  choose W Q hR hA using hPlans
  have hFields : (X).positions v.val = B.fields v.template := B.streamFields_of_short v
  have hCorrection (i : Fin S.messageCount) (hi : S.messageCode i = m) :
      (B.fields v.template).clockCorrection i = d.clockCorrection := by
    rw [← hFields]
    exact (hSend i hi).2.2.1.clock
  have hStd (i : Fin S.messageCount) (hi : S.messageCode i = m) (n : ℕ) (hn : 0 < n)
      (horizon : d.base+(n:ℤ)*A.scale.restartLength+G ≤ q) :
      StandardHead A f v.val (d.base+(n:ℤ)*A.scale.restartLength) :=
    (W i hi).standard n hn (fun z hz hz' => agrees_before_first hq z hz (hz'.trans_le horizon))
  have hCenter : A.center s-s ≤ G := by
    have hH := B.center_offset_bounds.2
    have hL := B.frontHead_le_stride V.hE
    have hP := B.stride_le_width
    change s+B.clocks.lag+(D).offset α-s ≤ G
    rw [hG]
    omega
  obtain ⟨copies,hCard,_,hCopies⟩ := S.active_message_copies m hm
  obtain ⟨i₀,hi₀⟩ : copies.Nonempty := Finset.card_pos.mp (by rw [hCard]; unfold copiesPerMessage; omega)
  have hBase : d.base≤q := by
    have h := hRoom i₀
    change cut i₀+G ≤ q at h
    have hO := (hSizes i₀).1
    dsimp only [cut] at h
    omega
  have hSender (i : Fin S.messageCount) (hi : S.messageCode i = m) :
      Sender A f v.val (X).legal (P).Δ (P).I s (off i) ((P).contactOrigin f s)
        ((X).positions v.val |>.middle i) := by
    have h := (hSend i hi).2.2.2.1
    rwa [hOff] at h
  have hMid (i : Fin S.messageCount) (hi : S.messageCode i = m) :
      ((X).positions v.val).middle i = m.middle := by
    rw [hFields]
    exact congrArg Message.middle hi
  have hSend' (i : Fin S.messageCount) (hi : S.messageCode i = m) :
      Sender A f v.val (X).legal (P).Δ (P).I s (off i) ((P).contactOrigin f s) m.middle :=
    hMid i hi ▸ hSender i hi
  obtain ⟨i,hi,hCopy,hWide⟩ := B.choose_disagreement_index H V.hE v m hm hSend' Q hCorrection
    hScales (fun i hi => hR i hi) (P).long (by rw [B.width_eq]; exact le_rfl) hClock hq hBase hqEnd hWhole hse hCenter
    (hStd i₀ (hCopies i₀ hi₀))
  have hS := hSend i hCopy
  let fields : Fields := ⟨((X).positions v.val).row i,((X).positions v.val).middle i,(X).normalizeShift v.val i⟩
  have hData := DeepPhysical.sender_base_offset_bounds H (hSender i hCopy) hNear
  have hMarked (hr : fields.row = .marked) : A.normalize v.val s-4*A.scale.width ≤ d.base :=
    hData.2 (hS.2.2.1.row.symm.trans hr)
  have hBaseShift (hr : fields.row ≠ .marked) : fields.normalizedShift = d.base-A.normalize v.val s :=
    hS.2.2.1.normalization (fun hm => hr (hS.2.2.1.row.trans hm))
  have hShift : -A.scale.width ≤ fields.normalizedShift ∧ fields.normalizedShift ≤ A.scale.width := by
    by_cases hRow : fields.row = .marked
    · have hCode : (S.messageCode i).row = .marked := by
        change (B.streamFields v.val).row i = .marked at hRow
        rwa [B.streamFields_of_short v] at hRow
      have hEq : fields.normalizedShift = 0 := by
        change B.messageShift (S.messageCode i) v.val = 0
        unfold messageShift
        rw [dite_eq_left v.property]
        simp only [templateMessageShift,hCode,reduceCtorEq,ite_false]
      rw [hEq,hW]
      omega
    · rw [hBaseShift hRow]
      refine ⟨?_,hData.1⟩
      have hNorm := H.normalization v.val s
      unfold d
      cases hc : (P).contactOrigin f s with
      | none => rw [data_plain]; dsimp only; omega
      | some t =>
        have hNT := H.normalization v.val t
        obtain ⟨hL,hU⟩ := abs_le.mp (show |t-s| ≤ A.scale.width-A.normalizationBound by have := hNear t hc; omega)
        cases hη : A.η f t with
        | none => rw [data_unmarked A hη]; dsimp only; omega
        | some a =>
          have h := hS.2.2.1.row
          change fields.row = (data A f v.val s ((P).contactOrigin f s)).row at h
          rw [hc,data_marked A hη] at h
          exact (hRow h).elim
  have hMiddle (hFail : ¬ TailTest A.scale fields (q-d.base)) :
      fields.middle = true ∧ 65*A.scale.restartLength ≤ 100*(q-d.base) ∧
        q-d.base < A.scale.upper ((q-d.base)%A.scale.modulus) ∧
        ∃ b, A.scale.unmarkedEnd d.base q = some b := by
    apply DeepPhysical.initial_middle_if_needed H (hSender i hCopy) hNear hq fields hS.2.2.1.row hBaseShift _ hFail
    rcases hClass with hr | ⟨hr,hB⟩ | ⟨hm',hR',hReg⟩
    · exact .inl hr
    · exact .inr (.inl ⟨hS.2.2.1.row.trans hr,hB⟩)
    · have h : fields.middle = true := (hMid i hCopy).trans hm'
      exact .inr (.inr ⟨h,h,hR',hReg⟩)
  have hLegal (n : ℕ) : (X).legal v.val (cut i+(n:ℤ)*(X).padLength) := by
    change (X).legal v.val (cut i+(n:ℤ)*(B.restart.toNat:ℤ))
    have hDiv : (v.template.period : ℤ) ∣ (n:ℤ)*B.restart :=
      (B.template_period_dvd_restart _).trans (dvd_mul_left _ _)
    rw [B.restart_cast]
    apply (B.phases.legal_add_period v _ _ hDiv).mpr
    have h := (hSender i hCopy).legal_cut
    exact h
  have hLong : (X).promiseMin ≤ (piece f s (cut i)).length := by
    have hB := (sender_base_range H (hSender i hCopy)).1
    change s-5*A.scale.width ≤ d.base at hB
    rw [hW] at hB
    have hOffLo := (B.offset_actual v.template i).2.2.2.1
    have hAdj := B.adjust_room
    have hMargin := S.margin_pos
    have hG₀ : 0 ≤ G := by rw [hG]; omega
    apply Int.ofNat_le.mp
    rw [length_piece (hCuts i).1.le]
    change ((G.toNat+(D).adjustLength:ℕ):ℤ) ≤ cut i-s
    rw [Nat.cast_add,Int.toNat_of_nonneg hG₀,hG]
    dsimp only [cut,off]
    omega
  have hInput := Program.promised_prefix_of_long_send X (hCuts i).1.le (hCuts i).2 hLong hLeft
  have hLimit : 2*A.scale.restartLength+4*A.scale.width ≤ ((X).limit : ℤ) := by
    change 2*A.scale.restartLength+4*A.scale.width ≤ ((3*B.restart).toNat:ℤ)
    rw [hN,hW,Int.toNat_of_nonneg (by omega)]
    omega
  have hMin : G+(A.adjustLength:ℤ) ≤ ((X).promiseMin:ℤ) := by
    change G+((D).adjustLength:ℤ) ≤ ((G.toNat+(D).adjustLength:ℕ):ℤ)
    rw [Nat.cast_add, Int.toNat_of_nonneg (by rw [hG]; omega)]
  obtain ⟨W',Q',hR',hA'⟩ := B.plans_of_send V.index V.β' V.F V.σ V.β V.hE hS
  apply (P).picked_disagreement_cover X V.mail S.messageCode (i := i) rfl rfl (P).length rfl
    hClock H (by change 0 < G; rw [hG]; omega) (by change 21*A.scale.width ≤ G; rw [hG,hW])
    hLimit hMin (by rw [hOff]; exact (hSizes i).1) (by rw [hOff]; exact (hSizes i).2)
    (fun w t => by have h := B.phases.legal_shift w t t; rw [sub_self] at h; exact h.symm)
    (hRoom i) hCenter W'.center hS (hCuts i).1 hs he hqEnd hq hInput Q' hR' hA'
    (hStd i hCopy) hLegal hShift.1 hShift.2 hMarked (fun _ h => hMiddle h) _ hFollowing
  change Decodes B.deepScales A.clock A.badClock (B.streamFields v.val) S.indices S.positions
    (cut i) (wideObservation q S.compensationLimit) i
  rw [B.streamFields_of_short v]
  exact hWide

end StarHeight.Params.EarlyScales.Concrete.Valid
