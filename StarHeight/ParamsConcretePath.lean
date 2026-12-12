module

public import StarHeight.ParamsFinish
public import StarHeight.ParamsAdvancedLate
public import StarHeight.DeepLaw

/-! Actual deep sendings satisfy the geometric and local conditions for state transport. -/

@[expose] public section

open OAI.GeneralizedStarHeight LocalMarkers RightRegular
open StarHeight.EarlyPlan StarHeight.EpisodeOuter StarHeight.EpisodeTerminal
open StarHeight.DeepHead StarHeight.DeepTracking StarHeight.EarlyState
open scoped Classical

namespace StarHeight.Params.EarlyScales.Concrete.Valid

variable {α M : Type*} [Fintype α] [Nonempty α] [Monoid M] [Fintype M]
  {g K r : ℕ} [NeZero g]
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j} {T : FreeMonoid α →* M} {E : ℤ}
  {B : Concrete S S.clockCorrection T E} (V : B.Valid)

set_option maxHeartbeats 1300000 in
theorem path {f : ℤ → α} {s b e : ℤ} {x : Space M} {promise : ℤ → List α → Prop}
    {left right : EarlyPlan.Join α M g K r} {final : Bool}
    (R : Program.DeepFactor V.tests f s b left right final)
    (hRun : V.program.RegularRun f e) (hStart : V.program.run.Reach f s) (hBefore : s < e)
    (hReady : V.program.ready f e x promise s left) (hContacts : V.program.Contacts V.mail) :
    V.program.Path V.mail (S.messageCode R.senderIndex) f R.senderPhase s
      ((V.tests.positions R.senderPhase).offset R.senderIndex) e x := by
  let P := V.program
  let m := S.messageCode R.senderIndex
  let v := R.senderPhase
  let i := R.senderIndex
  let a := (V.tests.positions v).offset i
  let k := R.sendingCut
  have hSender := R.send.2.2.2.1
  let w : ShortStream α B.clocks.terminalSizes.spacing := ⟨v,(P.E.seed_spec.mp hSender.seed).1⟩
  have hFields : B.streamFields v = B.fields w.template := B.streamFields_of_short w
  have hOffset : a = B.offsets w.template i := B.streamFields_offset w i
  have hMid : (B.streamFields v).middle i = m.middle := by
    rw [hFields]
    rfl
  have hRow : m.row = (data P.E f v s (P.contactOrigin f s)).row := by
    have h := R.send.2.2.1.row
    change (B.streamFields v).row i = _ at h
    rw [hFields] at h
    exact h
  have hS : Sender P.E f v B.phases.Legal P.Δ P.I s a (P.contactOrigin f s) m.middle := by
    rw [←hMid]
    exact hSender
  have hS₀ : Sender P.E f v (fun _ _ => True) P.Δ P.I s a (P.contactOrigin f s) m.middle :=
    ⟨hS.no_marker,hS.good_head,hS.seed,hS.contact_base,hS.displacement,hS.auxiliary_agrees,
      hS.continuation,trivial,hS.middle_tests⟩
  have hk : k = P.pivot f v s+a := R.send.2.1
  have hDispatch : P.dispatch V.mail m f v s (P.pivot f v s+a)
      (P.run.state f e x s,P.run.record f s) := by
    have h := R.send.2.2.2.2
    change P.dispatch V.mail m f v s (P.pivot f v s+a) left.1 at h
    have hState : left.1 = (P.run.state f e x s,P.run.record f s) := Prod.ext hReady.1 hReady.2.1
    rwa [hState] at h
  let H := B.frontLaw V.hE V.index V.β' V.F V.σ (B.earlyAllow B.trackingTolerance)
    (fun _ _ _ h => B.earlyAllow_reject _ h)
  let L := B.pathSetup V.index V.β' V.F V.σ V.hE
  have hG := B.path_tracking V.index V.β' V.F V.σ
  have hCenter : P.E.center s ≤ s+40*P.E.scale.width := by
    have hShort : P.E.center s ≤ s+35*P.E.scale.width := L.short s
    have hPos : 0 < P.E.scale.width := V.width_pos
    omega
  refine ⟨L.windows H hG,H.small,L.inset,hContacts,hRun,hStart,hBefore,hReady.2.2.1,hS₀,hRow,
    hDispatch,L.point H hS,hCenter,B.path_point_early V.index V.β' V.F V.σ hS,?_,
    L.standard H hG hS,?_⟩
  · change a ≤ P.E.scale.restartLength
    rw [hOffset]
    exact B.path_offset_fit V.index V.β' V.F V.σ w.template i
  · intro n z q hQ hc hLate
    change P.S.contact P.A f s = none at hc
    have hPlain : P.pivot f v s = P.E.normalize v s := by
      unfold Program.pivot
      simp only [Program.contactOrigin,hc,Option.map_none,data_plain]
    have hK : k = P.E.normalize v s+B.offsets w.template i := by rw [hk,hPlain,hOffset]
    have hSend : Sender P.E f w.val B.phases.Legal P.Δ P.I s (B.offsets w.template i)
        (P.contactOrigin f s) m.middle := by
      rw [←hOffset]
      exact hS
    have hEncode : m.head = V.mail.encode f v s k := by
      rw [hk]
      exact hDispatch.2.2.2.1
    have hBeforeHead : P.E.center s ≤ k := by
      have hRoom := B.deepSendRoom V.index V.β' V.F V.σ V.β V.hE R.send
      have hHead := B.center_offset_bounds.2
      have hMargin := S.margin_pos
      change s+B.clocks.lag+B.clocks.terminalSizes.offset α ≤ k
      change s+B.frontHead+6*S.margin ≤ k at hRoom
      omega
    have hAg : AgreesOn f v (P.E.center s) k := by
      rw [hk]
      exact hS.continuation
    have hQ' := DeepJoin.firstAfter_cut hQ hBeforeHead hAg
    have hBase : P.pivot f v s+(n:ℤ)*B.restart.toNat = P.E.normalize v s+(n:ℤ)*B.restart.toNat := by
      rw [hPlain]
    exact B.advancedAt V.index V.β' V.F V.σ V.hE V.β V.covariant w i hSend hc hK hEncode
      hQ' n hBase hLate

end StarHeight.Params.EarlyScales.Concrete.Valid
