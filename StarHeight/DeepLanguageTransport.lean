module

public import StarHeight.DeepLanguage
public import StarHeight.DeepLocal
public import StarHeight.DeepReadTranslate

@[expose] public section

namespace StarHeight.DeepLanguage.Tests

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers
open EpisodeTerminal EpisodeTerminal.Parameters DeepFilter DeepStop DeepReceiver DeepHead
open DeepLocal DeepTranslate Params
open scoped Computability

variable {α V ι R U : Type*} [AddCommGroup V]
variable {E : Tests α V ι R U}

structure Covariant (E : Tests α V ι R U) : Prop where
  terminal : E.terminal.Covariant
  legal : ∀ v t k, E.legal v k → E.legal (shiftStream v t) (k - t)
  positions : ∀ v t, E.positions (shiftStream v t) = E.positions v
  indices : ∀ v t, E.indices (shiftStream v t) = E.indices v
  normalized : ∀ v t, E.normalizeShift (shiftStream v t) = E.normalizeShift v
  contact : ∀ f s t, E.contact (shiftStream f t) (s - t) = (E.contact f s).map (· - t)
  send : ∀ i f v s r t, E.payload.send i f v s r →
    E.payload.send i (shiftStream f t) (shiftStream v t) (s - t) r
  receive : ∀ i f v k b kind r t, E.payload.receive i f v k b kind r →
    E.payload.receive i (shiftStream f t) (shiftStream v t) (k - t) (b - t) kind r

theorem SendAt.translate (C : E.Covariant) {f v : ℤ → α} {s k : ℤ} {r : R} {i : ι}
    (H : E.SendAt f v s k r i) (t : ℤ) :
    E.SendAt (shiftStream f t) (shiftStream v t) (s - t) (k - t) r i := by
  obtain ⟨hi, hk, hFields, hSender, hPayload⟩ := H
  unfold SendAt
  rw [C.indices, C.positions, C.contact, data_translate C.terminal]
  refine ⟨hi, ?_, ?_, hSender.translate C.terminal C.legal t, C.send i f v s r t hPayload⟩
  · simp only [moveBase]
    omega
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa only [C.positions, moveBase] using hFields.row
    · simpa only [C.positions, moveBase] using hFields.clock
    · simpa only [C.positions, moveBase] using hFields.shift
    · simpa only [C.positions, moveBase] using hFields.residue
    · simpa only [C.normalized, moveBase, normalize_shift C.terminal, sub_sub_sub_cancel_right]
        using hFields.normalization

theorem ReceiveAt.translate (C : E.Covariant) {f v : ℤ → α} {k b e : ℤ} {mode : Bool}
    {p : List α} {r : R} {i : ι} {kind : Kind} (H : E.ReceiveAt f v k b e mode p r i kind) (t : ℤ) :
    E.ReceiveAt (shiftStream f t) (shiftStream v t) (k - t) (b - t) (e - t) mode p r i kind := by
  obtain ⟨hRead, hKind, hPayload⟩ := H
  unfold ReceiveAt
  rw [C.positions, C.indices, C.normalized]
  refine ⟨?_, hKind, C.receive i f v k b kind r t hPayload⟩
  have hP : (fun z : ℤ => z = b - t ∧ p ≠ []) = (fun z : ℤ => z + t = b ∧ p ≠ []) := by
    funext z
    apply propext
    exact and_congr_left' (by omega)
  rw [hP]
  exact receiver_translate C.terminal C.legal hRead t

structure Local (E : Tests α V ι R U) : Prop where
  bounds : E.terminal.Bounds
  adjustment_fit : (E.terminal.adjustLength : ℤ) ≤ 2 * E.terminal.scale.width
  sender_window : ∀ f f' v s k r i, E.SendAt f v s k r i → AgreesOn f f' s k →
    SendWindow E.terminal f f' s k E.prediction (E.contact f s)
  sender_contact : ∀ f f' v s k r i, E.SendAt f v s k r i → AgreesOn f f' s k →
    E.contact f s = E.contact f' s
  sender_payload : ∀ f f' v s k r i, E.SendAt f v s k r i → AgreesOn f f' s k →
    E.payload.send i f' v s r
  receiver_window : ∀ f f' v k b e mode p r i kind,
    E.ReceiveAt f v k b e mode p r i kind → AgreesOn f f' k e → b ≤ e → kind = .absorb →
    HeadWindow E.terminal f f' (k - (E.positions v).offset i + E.terminal.scale.restartLength) k e
  receiver_payload : ∀ f f' v k b e mode p r i kind,
    E.ReceiveAt f v k b e mode p r i kind → AgreesOn f f' k e → b ≤ e →
    (kind = .nextSender → b + E.promiseMin ≤ e) → E.payload.receive i f' v k b kind r

theorem SendAt.congr (C : E.Local) {f f' v : ℤ → α} {s k : ℤ} {r : R} {i : ι}
    (H : E.SendAt f v s k r i) (he : AgreesOn f f' s k) :
    E.SendAt f' v s k r i := by
  have hWindow := C.sender_window _ _ _ _ _ _ _ H he
  have hContact := C.sender_contact _ _ _ _ _ _ _ H he
  have hPayload := C.sender_payload _ _ _ _ _ _ _ H he
  obtain ⟨hi, hk, hFields, hSender, _⟩ := H
  obtain ⟨hData, hSend⟩ := sender_congr he hWindow hk.symm hSender
  unfold SendAt
  rw [← hContact]
  exact ⟨hi, (congrArg (fun z : BaseData => z.base + (E.positions v).offset i) hData) ▸ hk,
    hData ▸ hFields, hSend, hPayload⟩

theorem ReceiveAt.congr (C : E.Local) {f f' v : ℤ → α} {k b e : ℤ} {mode : Bool}
    {p : List α} {r : R} {i : ι} {kind : Kind} (H : E.ReceiveAt f v k b e mode p r i kind)
    (he : AgreesOn f f' k e) (hbe : b ≤ e) (hlook : kind = .nextSender → b + E.promiseMin ≤ e) :
    E.ReceiveAt f' v k b e mode p r i kind := by
  have hWindow := C.receiver_window _ _ _ _ _ _ _ _ _ _ _ H he hbe
  have hPayload := C.receiver_payload _ _ _ _ _ _ _ _ _ _ _ H he hbe hlook
  exact ⟨read_congr C.bounds C.adjustment_fit he hbe hWindow H.1, H.2.1, hPayload⟩

theorem realizes_shift {w : List α} {f : ℤ → α} {s : ℤ} (h : Realizes w s f) (t : ℤ) :
    Realizes w (s - t) (shiftStream f t) := by
  intro i
  change f (s - t + i.val + t) = w[i.val]
  rw [show s - t + (i.val : ℤ) + t = s + i.val by ring]
  exact h i

theorem send_of_at (C : E.Covariant) {w : List α} {f v : ℤ → α} {s : ℤ} {j : Join α R}
    {i : ι} (hWord : Realizes w s f) (hSend : E.SendAt f v s (s + w.length) j.1 i)
    (hPrefix : j.2 <+: w) : w ∈ E.send j := by
  have hh := hSend.translate C s
  rw [sub_self, add_sub_cancel_left] at hh
  have hw := realizes_shift hWord s
  rw [sub_self] at hw
  exact ⟨hPrefix, shiftStream f s, shiftStream v s, i, hw, hh⟩

theorem send_at_of_mem (C : E.Covariant) (L : E.Local)
    {w : List α} {f : ℤ → α} {s : ℤ} {j : Join α R}
    (hw : w ∈ E.send j) (hf : Realizes w s f) :
    ∃ v i, E.SendAt f v s (s + w.length) j.1 i := by
  obtain ⟨_, f', v, i, hw', hSend⟩ := hw
  let g := shiftStream f' (-s)
  have hg : Realizes w s g := by
    simpa only [zero_sub, neg_neg] using realizes_shift hw' (-s)
  have hS := hSend.translate C (-s)
  rw [zero_sub, neg_neg, sub_neg_eq_add, add_comm (w.length : ℤ) s] at hS
  exact ⟨shiftStream v (-s), i, hS.congr L (hg.agrees hf (List.prefix_refl _))⟩

theorem receive_of_at (C : E.Covariant) {w : List α} {f v : ℤ → α} {k : ℤ}
    {j : Join α R} {i : ι} {kind : Kind} (hWord : Realizes (w ++ j.2) k f)
    (hRead : E.ReceiveAt f v k (k + w.length) (k + (w ++ j.2).length) false j.2 j.1 i kind)
    (hSize : w.length ≤ E.limit)
    (hPromise : j.2 ≠ [] → j.2.length = E.promiseMin ∧ ∃ p ∈ E.send (j.1, []), j.2 <+: p) :
    w ∈ E.receive j := by
  have hh := hRead.translate C k
  simp only [sub_self, add_sub_cancel_left] at hh
  exact ⟨hSize, hPromise, shiftStream f k, shiftStream v k, i, kind,
    by simpa only [sub_self] using realizes_shift hWord k, hh⟩

theorem receive_at_of_mem (C : E.Covariant) (L : E.Local)
    {w : List α} {f : ℤ → α} {k : ℤ} {j : Join α R}
    (hw : w ∈ E.receive j) (hf : Realizes (w ++ j.2) k f) :
    ∃ v i kind, E.ReceiveAt f v k (k + w.length) (k + (w ++ j.2).length)
      false j.2 j.1 i kind := by
  obtain ⟨_, hmin, f', v, i, kind, hw', hRead⟩ := hw
  let g := shiftStream f' (-k)
  have hg : Realizes (w ++ j.2) k g := by
    simpa only [zero_sub, neg_neg] using realizes_shift hw' (-k)
  have hR := hRead.translate C (-k)
  simp only [sub_neg_eq_add, zero_add, add_comm (w.length : ℤ) k,
    add_comm ((w ++ j.2).length : ℤ) k] at hR
  have he := (List.IsPrefix.length_le (show w <+: w ++ j.2 from ⟨j.2, rfl⟩))
  refine ⟨shiftStream v (-k), i, kind, hR.congr L (hg.agrees hf (List.prefix_refl _)) (by omega) ?_⟩
  intro hk
  have hm := (hmin (hR.2.1.mp hk)).1
  rw [List.length_append,hm,Nat.cast_add,add_assoc]

theorem finish_of_at (C : E.Covariant) {w : List α} {f v : ℤ → α} {k : ℤ}
    {r : R} {i : ι} {kind : Kind} (hWord : Realizes w k f)
    (hRead : E.ReceiveAt f v k (k + w.length) (k + w.length) true [] r i kind)
    (hSize : w.length ≤ E.limit) : w ∈ E.finish (E.output r) := by
  have hh := hRead.translate C k
  simp only [sub_self, add_sub_cancel_left] at hh
  exact ⟨hSize, shiftStream f k, shiftStream v k, i, kind, r,
    by simpa only [sub_self] using realizes_shift hWord k, rfl, hh⟩

theorem finish_at_of_mem (C : E.Covariant) (L : E.Local)
    {w : List α} {f : ℤ → α} {k : ℤ} {y : U} (hw : w ∈ E.finish y) (hf : Realizes w k f) :
    ∃ v i kind r, E.output r = y ∧ E.ReceiveAt f v k (k + w.length) (k + w.length)
      true [] r i kind := by
  obtain ⟨_, f', v, i, kind, r, hw', hr, hRead⟩ := hw
  let g := shiftStream f' (-k)
  have hg : Realizes w k g := by simpa only [zero_sub, neg_neg] using realizes_shift hw' (-k)
  have hR := hRead.translate C (-k)
  simp only [sub_neg_eq_add, zero_add, add_comm (w.length : ℤ) k] at hR
  exact ⟨shiftStream v (-k), i, kind, r, hr, hR.congr L (hg.agrees hf (List.prefix_refl _)) le_rfl
    (fun hk => (hR.2.1.mp hk rfl).elim)⟩

end StarHeight.DeepLanguage.Tests
