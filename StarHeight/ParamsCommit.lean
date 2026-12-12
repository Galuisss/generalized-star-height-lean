module

public import StarHeight.StateCommit
public import StarHeight.DeepConcreteRecord
public import StarHeight.DeepConcreteVerify
public import StarHeight.ParamsValidCompletion
public import StarHeight.ParamsConcretePath

/-! Verification of an arbitrary physical pair with the chosen parameters. -/

@[expose] public section

namespace StarHeight.Params.EarlyScales.Concrete.Valid
open OAI.GeneralizedStarHeight LocalMarkers
open EarlyPlan EarlyState EpisodeTerminal DeepHead DeepFilter DeepStop
open scoped Classical

variable {α M : Type*} [Fintype α] [Nonempty α] [Monoid M] [Fintype M]
  {g K r : ℕ} [NeZero g]
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j} {T : FreeMonoid α →* M} {E : ℤ}
  {B : Concrete S S.clockCorrection T E} (V : B.Valid)

set_option maxHeartbeats 2000000 in
theorem factorResult {f : ℤ → α} {s b e : ℤ} {x : Space M}
    {promise : ℤ → List α → Prop} {left right : Join α M g K r} {final : Bool}
    (F : Program.DeepFactor V.tests f s b left right final)
    (hRun : V.program.RegularRun f e)
    (hStart : V.program.run.Reach f s)
    (hReady : V.program.ready f e x promise s left)
    (hsize : b+(right.2.length:ℤ) ≤ e)
    (hv : V.tests.Local) (hEnd : final = true → b = e ∧ right.2 = []) :
    Program.DeepFactorResult V.program V.tests f e x s b left right final F := by
  let P := V.program
  let X := V.tests
  let v := F.senderPhase
  let i := F.senderIndex
  let m := S.messageCode i
  let a := (X.positions v).offset i
  have hse : s < e := (F.first.trans_le (F.padding.trans F.last)).trans_le (by omega)
  obtain ⟨H⟩ := B.verify_concrete_factor V.index V.β' V.F V.σ V.β V.hE F hv
    hRun.parsed hStart hReady.2.2.1 hsize hEnd
  have R := V.path F hRun hStart hse hReady V.contacts
  have hper : DeepCross.ShortPeriod P.E.searches.d v := (P.E.seed_spec.mp R.sender.seed).1
  let w : ShortStream α B.clocks.terminalSizes.spacing := ⟨v,hper⟩
  have hPos : X.positions v = B.fields w.template := B.streamFields_of_short w
  have hoff : a = B.offsets w.template i := B.streamFields_offset w i
  have hRow : (X.positions v).row i = m.row := by rw [hPos];rfl
  have hMid : (X.positions v).middle i = m.middle := by rw [hPos];rfl
  have hMarked : m.row = .marked → X.normalizeShift v i = 0 := by
    intro hm
    change B.messageShift m v = 0
    simp [messageShift,templateMessageShift,hm]
  have ⟨hLo,hHi⟩ := (B.offset_actual w.template i).2.2.2
  rw [←hoff] at hLo hHi
  let G := B.frontLaw V.hE V.index V.β' V.F V.σ (B.earlyAllow B.trackingTolerance)
    (fun _ _ _ h => B.earlyAllow_reject _ h)
  have L := B.pathSetup V.index V.β' V.F V.σ V.hE
  refine P.commit_verified V.mail X S.messageCode H rfl rfl rfl rfl rfl
    hRow hMid hMarked G L V.completion R hLo hsize ?_
  intro t msg δ hshift hd hk hp hs hstop
  have hn := B.restart_cast
  have hStd := (B.plans_of_send V.index V.β' V.F V.σ V.β V.hE F.send).1.standard
  have ht : t = P.pivot f v s+(H.blocks:ℤ)*B.restart := by unfold t;rw [hn]
  change F.receivingCut = P.pivot f v s+a+(H.blocks:ℤ)*B.restart.toNat at hk
  rw [hn] at hk
  obtain ⟨hmove,hrecord⟩ := B.concrete_record_post V.index V.β' V.F V.σ V.β V.hE w R
    ht hk hLo hHi hp hshift hd hstop hs hStd
  refine ⟨fun h => ?_,hrecord⟩
  change P.moveRecord msg f v F.receivingCut (t+B.restart.toNat) = P.run.record f (t+B.restart.toNat)
  rw [hn]
  exact hmove (.inl h)

end StarHeight.Params.EarlyScales.Concrete.Valid
