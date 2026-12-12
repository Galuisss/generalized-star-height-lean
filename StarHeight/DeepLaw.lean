module

public import StarHeight.DeepPhysicalSeparation
public import StarHeight.DeepProgramClear
public import StarHeight.DeepProgramRecord
public import StarHeight.DeepPhysicalCoverage

@[expose] public section

namespace StarHeight.EarlyPlan.Program

open OAI.GeneralizedStarHeight WordIntervals
open DeepStop DeepLanguage EarlyState
open scoped Computability

variable {α W M ι : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N : ℕ}
variable (P : Program α W M g K r d N)
variable (E : Tests α W ι (Space M × Memory M g K r) (Space M))
variable (allow : (ℤ → α) → ℤ → ℤ → Prop)
variable (f : ℤ → α) (e : ℤ) (x : Space M) (promise : ℤ → List α → Prop)
local notation "J" => EarlyPlan.Join α M g K r

/-- A pair of deep tests with its cuts located in the actual periodic word. -/
structure DeepFactor (s b : ℤ) (left right : J) (final : Bool) where
  sendingCut : ℤ
  receivingCut : ℤ
  first : s < sendingCut
  padding : sendingCut ≤ receivingCut
  last : receivingCut ≤ b
  senderPhase : ℤ → α
  receiverPhase : ℤ → α
  senderIndex : ι
  receiverIndex : ι
  kind : Kind
  send : E.SendAt f senderPhase s sendingCut left.1 senderIndex
  pads : E.Padding f sendingCut receivingCut
  receive : E.ReceiveAt f receiverPhase receivingCut b (b + right.2.length)
    final right.2 right.1 receiverIndex kind

/-- The effective result of the actual paired tests. The record and state
equalities concern the original run through all intervening full episodes. -/
structure DeepFactorResult (s b : ℤ) (left right : J) (final : Bool)
    (F : DeepFactor E f s b left right final) : Prop where
  boundary : P.run.Reach f b
  clear : P.clear f e b
  state : right.1.1 = P.run.state f e x b
  record : final = false → right.1.2 = P.run.record f b

/-- Coverage data before conversion to word languages. The chosen prefix is
present at the new boundary and, if nonempty, has the promised next send. -/
structure DeepCover (s b : ℤ) (left right : J) (final : Bool) extends DeepFactor E f s b left right final where
  incoming : left.2 <+: piece f s sendingCut
  outgoing : Realizes right.2 b f
  bounded : (piece f receivingCut b).length ≤ E.limit
  next : right.2 ≠ [] → right.2.length = E.promiseMin ∧
    ∃ p ∈ E.send (right.1, []), right.2 <+: p

private theorem deep_promise_present {j : J} {p w : List α}
    (hSend : p ∈ (P.joint allow E.transmission).send j) (hPrefix : p <+: w) :
    j.2 <+: w := by
  rcases (Language.mem_add ..).mp hSend with h | h
  · rw [h.1.2]
    exact List.nil_prefix
  · exact E.promises_realize h hPrefix

/-- Physical verification of a paired test and geometric selection of a
covered pair suffice for the joint transmission invariant. -/
theorem deepLaw_of_factors (C : E.Covariant) (L : E.Local)
    (hOutput : ∀ r : Space M × Memory M g K r, E.output r = r.1)
    (hEmpty : ∀ s, promise s [])
    (hVerify : ∀ s b left right final (F : DeepFactor E f s b left right final),
      P.run.Reach f s → b ≤ e → P.ready f e x promise s left →
      b + (right.2.length : ℤ) ≤ e → (final = true → b = e ∧ right.2 = []) →
      DeepFactorResult P E f e x s b left right final F)
    (hPromise : ∀ s b left right final (_F : DeepFactor E f s b left right final),
      P.run.Reach f s → s < b → b < e → P.ready f e x promise s left →
      right.2 <+: piece f b e → (right.2 ≠ [] → right.2.length = E.promiseMin) → promise b right.2)
    (hCover : ∀ s j, P.run.Reach f s → s < e → P.ready f e x promise s j → ¬ P.useEarly f s j →
      P.canPlan f s j →
      (∃ right : J, right.2 = [] ∧ Nonempty (DeepCover E f s e j right true)) ∨
      ∃ b right, b < e ∧ b + (right.2.length : ℤ) ≤ e ∧ promise b right.2 ∧
        P.canPlan f b right ∧
        Nonempty (DeepCover E f s b j right false)) :
    P.DeepLaw allow E.transmission f e x promise := by
  constructor
  · exact hEmpty
  · intro s j y hs hse hr hw
    obtain ⟨k,l,v,u,i,n,kind,m,hsK,hkl,hlE,hSend,hPad,hOut,hReceive⟩ :=
      E.finish_to_pieces C L hse.le hw
    let right : J := (m, [])
    have hR : E.ReceiveAt f u l e (e + right.2.length) true right.2 right.1 n kind := by
      simpa only [right, List.length_nil, Nat.cast_zero, add_zero] using hReceive
    let F : DeepFactor E f s e j right true :=
      ⟨k,l,hsK,hkl,hlE,v,u,i,n,kind,hSend,hPad,hR⟩
    have hResult := hVerify s e j right true F hs le_rfl hr (by simp [right]) (fun _ => ⟨rfl,rfl⟩)
    rw [← hOut, hOutput]
    exact hResult.state
  · intro s j b j' hs hsb hbe hr hw hNext
    obtain ⟨p,hp,hpW⟩ := hNext
    have hPre := deep_promise_present P E allow hp hpW
    have hw' := DeepLanguage.Tests.realizes_promised hbe.le hPre
    have hSize := hPre.length_le
    have hLen := length_piece (f := f) hbe.le
    have hEvidence : b + (j'.2.length : ℤ) ≤ e := by omega
    obtain ⟨k,l,v,u,i,n,kind,hsK,hkl,hlB,hSend,hPad,hReceive⟩ :=
      E.step_to_pieces C L hsb.le hw hw'
    let F : DeepFactor E f s b j j' false :=
      ⟨k,l,hsK,hkl,hlB,v,u,i,n,kind,hSend,hPad,hReceive⟩
    have hResult := hVerify s b j j' false F hs hbe.le hr hEvidence (by intro h; cases h)
    exact ⟨hResult.boundary,hResult.state,hResult.record rfl,hResult.clear,
      hPromise s b j j' false F hs hsb hbe hr hPre (E.step_promised_length hw)⟩
  · intro s j hs hse hr hDeep hCoverCare
    rcases hCover s j hs hse hr hDeep hCoverCare with ⟨right, hrgt, ⟨F⟩⟩ |
      ⟨b,right,hbe,hEvidence,hProm,hCoverNext,⟨F⟩⟩
    · left
      have hResult := hVerify s e j right true F.toDeepFactor hs le_rfl hr
        (by simp [hrgt]) (fun _ => ⟨rfl,hrgt⟩)
      have hReceive := F.receive
      rw [hrgt, List.length_nil, Nat.cast_zero, add_zero] at hReceive
      have hY : E.output right.1 = P.run.state f e x e := (hOutput _).trans hResult.state
      rw [← hY]
      exact E.finish_of_pieces C F.first.le F.padding F.last F.send F.pads hReceive F.incoming F.bounded
    · right
      have hResult := hVerify s b j right false F.toDeepFactor hs hbe.le hr hEvidence (by intro h; cases h)
      refine ⟨b,right,F.first.trans_le (F.padding.trans F.last),hbe,?_,hResult.boundary,
        ⟨hResult.state,hResult.record rfl,hResult.clear,hProm⟩,hCoverNext⟩
      exact E.step_of_pieces C F.first.le F.padding F.last F.send F.pads F.receive F.incoming
        F.outgoing F.bounded F.next

end StarHeight.EarlyPlan.Program
