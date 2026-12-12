module

public import StarHeight.DeepRecordPayload

@[expose] public section

namespace StarHeight.EarlyPlan.Program

open OAI.GeneralizedStarHeight WordIntervals
open EarlyState DeepLanguage DeepStop DeepFilter DeepReceiver
open scoped Computability

variable {α W M X ι : Type*} [AddCommGroup W] [Monoid M] [Fintype M]
variable {g K r d N h : ℕ} (P : Program α W M g K r d N)
variable (E : Tests α W ι (Space M × Memory M g K r) (Space M))
variable (B : Mail α W M X g K r d N h P) (tag : ι → Message M X g K r h)
local notation "J" => EarlyPlan.Join α M g K r

noncomputable def deepResult (i : ι) (f v : ℤ → α) (l b : ℤ)
    (kind : Kind) (p : List α) : J :=
  ((P.deliver B (tag i) f v l (l-(E.positions v).offset i) b kind,
    P.recordOut (tag i) f v l b kind), p)

theorem receive_at_of_read {f v : ℤ → α} {l b : ℤ} {kind : Kind}
    {p : List α} {mode : Bool} {i : ι}
    (hPayload : E.payload = P.payload B tag (fun v i => (E.positions v).offset i))
    (hKind : kind = .nextSender ↔ p ≠ [])
    (H : Read E.terminal (E.positions v) E.scales (E.indices v) E.early E.adjustmentBounds
      (E.normalizeShift v) E.legal (fun z => z = b ∧ p ≠ []) f v l (b + p.length) mode i kind b) :
    E.ReceiveAt f v l b (b + p.length) mode p (P.deepResult E B tag i f v l b kind p).1 i kind := by
  refine ⟨H, hKind, ?_⟩
  rw [hPayload]
  exact ⟨rfl,rfl⟩

theorem deepCover_of_read {f v : ℤ → α} {s k l b : ℤ} {j : J}
    {p : List α} {i : ι} {kind : Kind} {mode : Bool}
    (hPayload : E.payload = P.payload B tag (fun v i => (E.positions v).offset i))
    (hsk : s < k) (hkl : k ≤ l) (hlb : l ≤ b)
    (hSend : E.SendAt f v s k j.1 i) (hPadding : E.Padding f k l)
    (hKind : kind = .nextSender ↔ p ≠ [])
    (H : Read E.terminal (E.positions v) E.scales (E.indices v) E.early E.adjustmentBounds
      (E.normalizeShift v) E.legal (fun z => z = b ∧ p ≠ []) f v l (b + p.length) mode i kind b)
    (hIncoming : j.2 <+: piece f s k) (hOutgoing : Realizes p b f)
    (hSize : (piece f l b).length ≤ E.limit)
    (hNext : p ≠ [] → p.length = E.promiseMin ∧
      ∃ w ∈ E.send ((P.deepResult E B tag i f v l b kind p).1, []), p <+: w) :
    Nonempty (DeepCover E f s b j (P.deepResult E B tag i f v l b kind p) mode) := by
  have hRead := P.receive_at_of_read E B tag hPayload hKind H
  exact ⟨⟨⟨k,l,hsk,hkl,hlb,v,v,i,i,kind,hSend,hPadding,hRead⟩,hIncoming,hOutgoing,hSize,hNext⟩⟩

end StarHeight.EarlyPlan.Program
