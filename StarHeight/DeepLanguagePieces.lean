module

public import StarHeight.DeepLanguageTransport
public import StarHeight.DeepWordBlocks

@[expose] public section

namespace StarHeight.DeepLanguage.Tests

open OAI.GeneralizedStarHeight WordIntervals
open DeepStop
open scoped Computability

variable {α V ι R U : Type*} [AddCommGroup V]
variable {E : Tests α V ι R U}

theorem realizes_interval (f : ℤ → α) {a b : ℤ} (_h : a ≤ b) :
    Realizes (piece f a b) a f := by
  apply realizes_iff_segment.mpr
  unfold piece
  rw [length_segment]

private theorem split_three {f : ℤ → α} {s t : ℤ} {u v w : List α} (hst : s ≤ t)
    (h : piece f s t = (u ++ v) ++ w) :
    ∃ k l, s ≤ k ∧ k ≤ l ∧ l ≤ t ∧
      piece f s k = u ∧ piece f k l = v ∧ piece f l t = w := by
  rw [List.append_assoc] at h
  obtain ⟨hK, hu, hRest⟩ := Powers.split_piece hst h
  obtain ⟨hL, hv, hw⟩ := Powers.split_piece hK hRest
  exact ⟨s + u.length, s + u.length + v.length, by omega, by omega, hL, hu, hv, hw⟩

def Padding (E : Tests α V ι R U) (f : ℤ → α) (k l : ℤ) : Prop :=
  piece f k l ∈ (DeepPads.padding E.terminal.searches.d E.padLength E.legal)∗

theorem step_of_pieces (C : E.Covariant) {f v u : ℤ → α}
    {s k l b : ℤ} {j j' : Join α R} {i n : ι} {kind : Kind}
    (hsk : s ≤ k) (hkl : k ≤ l) (hlb : l ≤ b) (hSend : E.SendAt f v s k j.1 i)
    (hPad : E.Padding f k l)
    (hReceive : E.ReceiveAt f u l b (b + j'.2.length) false j'.2 j'.1 n kind)
    (hPrefix : j.2 <+: piece f s k) (hNext : Realizes j'.2 b f)
    (hSize : (piece f l b).length ≤ E.limit)
    (hPromise : j'.2 ≠ [] → j'.2.length = E.promiseMin ∧ ∃ p ∈ E.send (j'.1, []), j'.2 <+: p) :
    piece f s b ∈ E.transmission.step j j' := by
  have hk : s + (piece f s k).length = k := by have h := length_piece (f := f) hsk; omega
  have hb : l + (piece f l b).length = b := by have h := length_piece (f := f) hlb; omega
  have he : l + ((piece f l b) ++ j'.2).length = b + j'.2.length := by
    rw [List.length_append, Nat.cast_add, ← add_assoc, hb]
  have hS := send_of_at C (realizes_interval f hsk) (hk.symm ▸ hSend) hPrefix
  have hR := receive_of_at C ((realizes_interval f hlb).append (hb.symm ▸ hNext))
    (by rw [hb, he]; exact hReceive) hSize hPromise
  rw [piece_append f hsk (hkl.trans hlb), piece_append f hkl hlb, ← List.append_assoc]
  exact Language.append_mem_mul (Language.append_mem_mul hS hPad) hR

theorem finish_of_pieces (C : E.Covariant) {f v u : ℤ → α}
    {s k l b : ℤ} {j : Join α R} {r : R} {i n : ι} {kind : Kind}
    (hsk : s ≤ k) (hkl : k ≤ l) (hlb : l ≤ b) (hSend : E.SendAt f v s k j.1 i)
    (hPad : E.Padding f k l)
    (hReceive : E.ReceiveAt f u l b b true [] r n kind)
    (hPrefix : j.2 <+: piece f s k) (hSize : (piece f l b).length ≤ E.limit) :
    piece f s b ∈ E.transmission.last j (E.output r) := by
  have hk : s + (piece f s k).length = k := by have h := length_piece (f := f) hsk; omega
  have hb : l + (piece f l b).length = b := by have h := length_piece (f := f) hlb; omega
  have hS := send_of_at C (realizes_interval f hsk) (hk.symm ▸ hSend) hPrefix
  have hR := finish_of_at C (realizes_interval f hlb) (hb.symm ▸ hReceive) hSize
  rw [piece_append f hsk (hkl.trans hlb), piece_append f hkl hlb, ← List.append_assoc]
  exact Language.append_mem_mul (Language.append_mem_mul hS hPad) hR

/-- Restore both cuts of an accepted interior factor in the physical word.
The following prefix is provided by the actual next factor. -/
theorem step_to_pieces (C : E.Covariant) (L : E.Local) {f : ℤ → α}
    {s b : ℤ} {j j' : Join α R} (hsb : s ≤ b) (h : piece f s b ∈ E.transmission.step j j')
    (hNext : Realizes j'.2 b f) :
    ∃ k l v u i n kind, s < k ∧ k ≤ l ∧ l ≤ b ∧ E.SendAt f v s k j.1 i ∧ E.Padding f k l ∧
      E.ReceiveAt f u l b (b + j'.2.length) false j'.2 j'.1 n kind := by
  obtain ⟨_, ⟨p, hp, pads, hPads, rfl⟩, w, hW, hWord⟩ := Language.mem_mul.mp h
  obtain ⟨k, l, hsk, hkl, hlb, hSend, hPad, hReceive⟩ := split_three hsb hWord.symm
  have hLenS := length_piece (f := f) hsk
  have hLenR := length_piece (f := f) hlb
  rw [hSend] at hLenS
  rw [hReceive] at hLenR
  have hPos := (E.send_length hp).1
  obtain ⟨v, i, hS⟩ := send_at_of_mem C L hp (hSend ▸ realizes_interval f hsk)
  obtain ⟨u, n, kind, hR⟩ := receive_at_of_mem C L hW
    ((hReceive ▸ realizes_interval f hlb).append (by convert hNext using 1; omega))
  have hk : s + p.length = k := by omega
  have hb : l + w.length = b := by omega
  have he : l + (w ++ j'.2).length = b + j'.2.length := by
    rw [List.length_append, Nat.cast_add, ← add_assoc, hb]
  rw [hk] at hS
  rw [hb, he] at hR
  exact ⟨k, l, v, u, i, n, kind, by omega, hkl, hlb, hS, (show E.Padding f k l from by unfold Padding; rw [hPad]; exact hPads), hR⟩

theorem finish_to_pieces (C : E.Covariant) (L : E.Local) {f : ℤ → α}
    {s b : ℤ} {j : Join α R} {y : U} (hsb : s ≤ b) (h : piece f s b ∈ E.transmission.last j y) :
    ∃ k l v u i n kind r, s < k ∧ k ≤ l ∧ l ≤ b ∧ E.SendAt f v s k j.1 i ∧ E.Padding f k l ∧
      E.output r = y ∧ E.ReceiveAt f u l b b true [] r n kind := by
  obtain ⟨_, ⟨p, hp, pads, hPads, rfl⟩, w, hW, hWord⟩ := Language.mem_mul.mp h
  obtain ⟨k, l, hsk, hkl, hlb, hSend, hPad, hReceive⟩ := split_three hsb hWord.symm
  have hLenS := length_piece (f := f) hsk
  have hLenR := length_piece (f := f) hlb
  rw [hSend] at hLenS
  rw [hReceive] at hLenR
  have hPos := (E.send_length hp).1
  obtain ⟨v, i, hS⟩ := send_at_of_mem C L hp (hSend ▸ realizes_interval f hsk)
  obtain ⟨u, n, kind, r, hr, hR⟩ := finish_at_of_mem C L hW (hReceive ▸ realizes_interval f hlb)
  have hk : s + p.length = k := by omega
  have hb : l + w.length = b := by omega
  rw [hk] at hS
  rw [hb] at hR
  exact ⟨k, l, v, u, i, n, kind, r, by omega, hkl, hlb, hS, (show E.Padding f k l from by unfold Padding; rw [hPad]; exact hPads), hr, hR⟩

theorem realizes_promised {f : ℤ → α} {b e : ℤ} {j : Join α R}
    (hbe : b ≤ e) (h : j.2 <+: piece f b e) : Realizes j.2 b f :=
  (realizes_interval f hbe).prefix h


theorem step_promised_length {w : List α} {j j' : Join α R}
    (H : w ∈ E.transmission.step j j') (h : j'.2 ≠ []) :
    j'.2.length = E.promiseMin := by
  obtain ⟨_,_,_,hw,_⟩ := Language.mem_mul.mp H
  exact (hw.2.1 h).1

end StarHeight.DeepLanguage.Tests
