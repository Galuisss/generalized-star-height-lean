module

public import StarHeight.DeepReceiver
public import StarHeight.Transmission

@[expose] public section

namespace StarHeight.DeepLanguage

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers
open EpisodeTerminal DeepFilter DeepStop DeepReceiver DeepHead
open scoped Computability

variable {α V ι R U : Type*} [AddCommGroup V]

/-- State and record fields carried at an ordinary boundary. The last field
is the bounded prefix promised by a preceding short-overrun receiver. -/
abbrev Join (α R : Type*) := R × List α

/-- The state and record checks of a deep message. They use the same index
as the geometric sender and receiver tests. -/
structure Payload (α ι R : Type*) where
  send : ι → (ℤ → α) → (ℤ → α) → ℤ → R → Prop
  receive : ι → (ℤ → α) → (ℤ → α) → ℤ → ℤ → Kind → R → Prop

structure Tests (α V ι R U : Type*) [AddCommGroup V] where
  terminal : Parameters α V
  positions : (ℤ → α) → Positions ι
  scales : Scales
  indices : (ℤ → α) → Finset ι
  early : Finset ℤ
  Δ : Set ℤ
  prediction : ℤ
  adjustmentBounds : ℤ
  normalizeShift : (ℤ → α) → ι → ℤ
  legal : (ℤ → α) → ℤ → Prop
  contact : (ℤ → α) → ℤ → Option ℤ
  payload : Payload α ι R
  startState : U → R
  output : R → U
  limit : ℕ
  promiseMin : ℕ
  padLength : ℕ
  period_bound : (padLength : ℤ) = scales.N
  sender_fit : ∀ f v s i,
    Sender terminal f v legal Δ prediction s ((positions v).offset i) (contact f s) ((positions v).middle i) →
      0 < (data terminal f v s (contact f s)).base + (positions v).offset i - s ∧
        (data terminal f v s (contact f s)).base + (positions v).offset i - s ≤ limit

namespace Tests

variable (E : Tests α V ι R U)

structure IndexMatches (v : ℤ → α) (i : ι) (base : BaseData) (s : ℤ) : Prop where
  row : (E.positions v).row i = base.row
  clock : (E.positions v).clockCorrection i = base.clockCorrection
  shift : (E.positions v).roundShift i = base.roundShift
  residue : (E.positions v).roundResidue i = base.roundResidue
  normalization : base.row ≠ .marked → E.normalizeShift v i = base.base - E.terminal.normalize v s

def SendAt (f v : ℤ → α) (s k : ℤ) (state : R) (i : ι) : Prop :=
  i ∈ E.indices v ∧
  k = (data E.terminal f v s (E.contact f s)).base + (E.positions v).offset i ∧
  E.IndexMatches v i (data E.terminal f v s (E.contact f s)) s ∧
  Sender E.terminal f v E.legal E.Δ E.prediction s ((E.positions v).offset i)
    (E.contact f s) ((E.positions v).middle i) ∧ E.payload.send i f v s state

def ReceiveAt (f v : ℤ → α) (k b e : ℤ) (endWord : Bool)
    (promised : List α) (state : R) (i : ι) (kind : Kind) : Prop :=
  Read E.terminal (E.positions v) E.scales (E.indices v) E.early E.adjustmentBounds
    (E.normalizeShift v) E.legal (fun z => z = b ∧ promised ≠ []) f v k e endWord i kind b ∧
    (kind = .nextSender ↔ promised ≠ []) ∧ E.payload.receive i f v k b kind state

def send (J : Join α R) : Language α :=
  {w | J.2 <+: w ∧ ∃ f v i, Realizes w 0 f ∧ E.SendAt f v 0 w.length J.1 i}

def receive (J : Join α R) : Language α :=
  {w | w.length ≤ E.limit ∧ (J.2 ≠ [] → J.2.length = E.promiseMin ∧
      ∃ p ∈ E.send (J.1, []), J.2 <+: p) ∧
    ∃ f v i kind, Realizes (w ++ J.2) 0 f ∧
      E.ReceiveAt f v 0 w.length (w ++ J.2).length false J.2 J.1 i kind}

def finish (y : U) : Language α :=
  {w | w.length ≤ E.limit ∧ ∃ f v i kind state, Realizes w 0 f ∧ E.output state = y ∧
      E.ReceiveAt f v 0 w.length w.length true [] state i kind}

theorem send_length {J : Join α R} {w : List α} (h : w ∈ E.send J) : 0 < w.length ∧ w.length ≤ E.limit := by
  obtain ⟨_, f, v, i, _, _, hk, _, H, _⟩ := h
  have he := E.sender_fit f v 0 i H
  rw [← hk, sub_zero] at he
  exact_mod_cast he

/-- One set of bounded physical sender, receiver and padding languages. -/
noncomputable def transmission : Transmission α U (Join α R) where
  start y := (E.startState y, [])
  send := E.send
  receive := E.receive
  finish := E.finish
  padding := DeepPads.padding E.terminal.searches.d E.padLength E.legal
  bound := max E.limit E.padLength
  send_size := fun _ _ h => (E.send_length h).2.trans (le_max_left _ _)
  receive_size := fun _ _ h => h.1.trans (le_max_left _ _)
  finish_size := fun _ _ h => h.1.trans (le_max_left _ _)
  pad_size := fun _ h => (DeepPads.size h).le.trans (le_max_right _ _)
  positive := fun _ h => Nat.not_lt_zero _ (E.send_length h).1

theorem send_promised_prefix {J : Join α R} {p : List α} (h : p ∈ E.send J) : J.2 <+: p := h.1

theorem promises_realize {J : Join α R} {p w : List α}
    (h : p ∈ E.send J) (hp : p <+: w) : J.2 <+: w :=
  (E.send_promised_prefix h).trans hp

/-- A promised receiver prefix is physically present whenever the next send
test succeeds on a prefix of the actual remaining word. -/
theorem receive_evidence_prefix {J : Join α R} {r p w : List α}
    (h : p ∈ E.send J) (hp : p <+: w) : r ++ J.2 <+: r ++ w := by
  obtain ⟨x, hx⟩ := E.promises_realize h hp
  exact ⟨x, by rw [List.append_assoc, hx]⟩

end Tests

end StarHeight.DeepLanguage
