module

public import StarHeight.CommitState
public import StarHeight.DeepRecordPayload
public import StarHeight.PathSetup

/-! Read the state and record of a verified physical factor using its
actual sending message. The receiver's normalization is checked on the
sending side. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program
open OAI.GeneralizedStarHeight WordIntervals LocalMarkers
open EarlyState EpisodeTerminal EpisodeTerminal.Parameters DeepStop DeepHead DeepCross
open DeepFilter DeepTracking
open scoped Classical

variable {α W M X ι : Type*} [AddCommGroup W] [Monoid M] [Fintype M]
  {g K r d N h : ℕ} (P : Program α W M g K r d N)
  (B : Mail α W M X g K r d N h P) (T : DeepTests α W ι M g K r)
  (tag : ι → Message M X g K r h) {f : ℤ → α} {s b e : ℤ} {x : Space M}
  {left right : Join α M g K r} {final : Bool}

set_option maxHeartbeats 1600000 in
theorem commit_verified {F : DeepFactor T f s b left right final}
    (H : P.DeepVerified T e F)
    (hTerm : T.terminal = P.E) (hContact : T.contact = P.contactOrigin)
    (hΔ : T.Δ = P.Δ) (hI : T.prediction = P.I)
    (hPayload : T.payload = P.payload B tag (fun v i => (T.positions v).offset i))
    (hRow : (T.positions F.senderPhase).row F.senderIndex = (tag F.senderIndex).row)
    (hMid : (T.positions F.senderPhase).middle F.senderIndex = (tag F.senderIndex).middle)
    (hMarked : (tag F.senderIndex).row = .marked → T.normalizeShift F.senderPhase F.senderIndex = 0)
    {allow n D} (G : P.FrontLaw T.legal allow T.scales.G D n)
    (L : P.PathSetup) (C : P.Completion B)
    (R : P.Path B (tag F.senderIndex) f F.senderPhase s
      ((T.positions F.senderPhase).offset F.senderIndex) e x)
    (h₀ : 28*P.E.scale.restartLength < 100*(T.positions F.senderPhase).offset F.senderIndex)
    (hsize : b + right.2.length ≤ e)
    (record :
      let t := P.pivot f F.senderPhase s+(H.blocks:ℤ)*N
      let m := tag F.senderIndex
      let δ := T.normalizeShift F.senderPhase F.senderIndex
      (m.row ≠ .marked → δ = P.pivot f F.senderPhase s - P.E.normalize F.senderPhase s) →
      δ ≤ P.E.scale.width →
      F.receivingCut = P.pivot f F.senderPhase s + (T.positions F.senderPhase).offset F.senderIndex +
        (H.blocks:ℤ)*N →
      AgreesOn f F.senderPhase (P.E.center s) F.receivingCut →
      AgreesOn f F.senderPhase F.receivingCut (F.receivingCut+T.scales.G) →
      Stops P.E f ⟨m.row,m.middle,δ⟩ t T.scales.G (b+right.2.length) (fun z => z=b ∧ right.2 ≠ [])
        (mismatch f F.senderPhase F.receivingCut (b+right.2.length)) F.kind b →
      (F.kind = .absorb → P.moveRecord m f F.senderPhase F.receivingCut (t+N) = P.run.record f (t+N)) ∧
      (F.kind ≠ .noDisagreement →
        P.recordOut m f F.senderPhase F.receivingCut b F.kind = P.run.record f b)) :
    DeepFactorResult P T f e x s b left right final F := by
  let v := F.senderPhase
  let i := F.senderIndex
  let a := (T.positions v).offset i
  let m := tag i
  let k := F.receivingCut
  let t := P.pivot f v s+(H.blocks:ℤ)*N
  let δ := T.normalizeShift v i
  have hbase : (data T.terminal f v s (T.contact f s)).base = P.pivot f v s := by
    rw [hTerm,hContact];rfl
  have hN : T.terminal.scale.restartLength = N := by rw [hTerm];exact P.length
  have hoff : k = P.pivot f v s + a + (H.blocks:ℤ)*N := by
    unfold k
    rw [H.cut,F.send.2.1,hN]
    exact congrArg (fun z => z+a+(H.blocks:ℤ)*N) hbase
  have hp : AgreesOn f v (P.E.center s) k := by rw [← hTerm];exact H.continuation
  have hs : AgreesOn f v k (k+T.scales.G) := by
    have hh := F.receive.1.continuation
    rw [H.phase] at hh
    exact hh
  have hshift : m.row ≠ .marked → δ = P.pivot f v s-P.E.normalize v s := by
    intro hn
    have hh := F.send.2.2.1.normalization (by rw [←F.send.2.2.1.row,hRow]; exact hn)
    rw [hTerm,hContact] at hh
    exact hh
  have hδ : δ ≤ P.E.scale.width := by
    by_cases hm : m.row = .marked
    · exact (hMarked hm).trans_le (G.arithmetic.bounds.width_pos).le
    exact (hshift hm).trans_le R.shift_size.1
  have hstop : Stops P.E f ⟨m.row,m.middle,δ⟩ t T.scales.G (b+right.2.length)
      (fun z => z=b ∧ right.2 ≠ []) (mismatch f v k (b+right.2.length)) F.kind b := by
    have hh := H.stop
    rw [hRow,hMid,hN,hTerm,hContact] at hh
    exact hh
  have hsnd := F.send.2.2.2.1
  rw [hTerm,hΔ,hI,hContact] at hsnd
  have hinsert := L.insert G hsnd h₀ H.blocks (by
    push_cast
    exact (show AgreesOn f v (P.E.center s) (P.pivot f v s+a+(H.blocks:ℤ)*N) from hoff ▸ hp))
  obtain ⟨hmove,hrecord⟩ := record hshift hδ hoff hp hs hstop
  have hout := R.commit C (t := t) (j := H.blocks) rfl hoff hinsert hp hshift hδ hstop hsize hmove
  have hr := P.received_at_factor T H hPayload
  rw [hN] at hr
  change P.arrival B m f v k ((data T.terminal f v s (T.contact f s)).base+(H.blocks:ℤ)*N)
    b F.kind right.1 at hr
  rw [hbase] at hr
  refine ⟨H.reachable,H.clear,hr.1.trans hout.symm,fun hfin => hr.2.trans (hrecord ?_)⟩
  intro hkind
  exact Bool.false_ne_true (hfin.symm.trans (F.receive.1.actual_end hkind))

end StarHeight.EarlyPlan.Program
