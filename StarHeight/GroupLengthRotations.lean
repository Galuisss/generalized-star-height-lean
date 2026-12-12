module

public import StarHeight.CountsTower
public import Mathlib.Data.List.Rotate

@[expose] public section

namespace StarHeight
open List
open scoped Computability

variable {α : Type*} {B : Language α}

theorem decode_rotated {u v : List (Codeword B)} (h : u.IsRotated v) :
    (decode B u).IsRotated (decode B v) := by
  obtain ⟨k, hk, rfl⟩ := isRotated_iff_mod.mp h
  rw [rotate_eq_drop_append_take hk, decode_append]
  conv_lhs => rw [← take_append_drop k u, decode_append]
  exact isRotated_append

private theorem split_decode_index {v : List (Codeword B)} {k : ℕ}
    (hk : k < (decode B v).length) :
    ∃ l c r, v = l ++ c :: r ∧ (decode B l).length ≤ k ∧
      k < (decode B l).length + c.val.length := by
  induction v generalizing k with
  | nil => simp at hk
  | cons c v ih =>
    rw [decode_cons, length_append] at hk
    by_cases h : k < c.val.length
    · exact ⟨[], c, v, rfl, by simp, by simpa⟩
    · obtain ⟨l, d, r, hv, hl, hd⟩ := ih (k := k - c.val.length) (by omega)
      refine ⟨c :: l, d, r, congrArg (List.cons c) hv, ?_, ?_⟩
      · rw [decode_cons, length_append]
        omega
      · rw [decode_cons, length_append]
        omega

/-- In one cyclic decoding, the first codeword boundary is within a word-length
bound of the chosen origin. Starting at that boundary rotates the codeword list. -/
theorem bounded_rotate_decode {u : List α} {v : List (Codeword B)} {b : ℕ}
    (hb : 0 < b) (hB : ∀ c ∈ B, List.length c ≤ b)
    (h : (decode B v).IsRotated u) :
    ∃ j < b, ∃ w, decode B w = u.rotate j ∧ v.IsRotated w := by
  obtain ⟨k, hk, hr⟩ := isRotated_iff_mod.mp h
  by_cases he : k = (decode B v).length
  · have h₁ : u = decode B v := by
      rw [← hr, he, rotate_eq_drop_append_take le_rfl]
      simp
    exact ⟨0, hb, v, by simp [h₁], IsRotated.refl _⟩
  have hlt : k < (decode B v).length := lt_of_le_of_ne hk he
  obtain ⟨l, c, r, rfl, hl, hc⟩ := split_decode_index hlt
  let i := k - (decode B l).length
  have hi : i < c.val.length := by dsimp [i]; omega
  let a := c.val.take i
  let d := c.val.drop i
  have hab : a ++ d = c.val := take_append_drop _ _
  have hala : a.length = i := by simp [a, Nat.min_eq_left hi.le]
  have hald : d.length = c.val.length - i := length_drop
  have he : (decode B l ++ a).length = k := by
    rw [length_append, hala]
    dsimp [i]; omega
  have hu : u = (d ++ decode B r) ++ (decode B l ++ a) := by
    rw [← hr, decode_append, decode_cons, ← hab]
    rw [show decode B l ++ (a ++ d ++ decode B r) =
      (decode B l ++ a) ++ (d ++ decode B r) by simp only [append_assoc], ← he,
      rotate_append_length_eq]
  by_cases hz : i = 0
  · have ha₀ : a = [] := by simp [a, hz]
    have hd₀ : d = c.val := by simp [d, hz]
    refine ⟨0, hb, c :: (r ++ l), ?_, ?_⟩
    · rw [rotate_zero, hu, ha₀, hd₀, decode_cons, decode_append]
      simp only [append_nil, append_assoc]
    · exact isRotated_append
  · have hdlt : d.length < b := by
      have hh := hB c.val c.property
      omega
    refine ⟨d.length, hdlt, (r ++ l) ++ [c], ?_, ?_⟩
    · rw [hu, show (d ++ decode B r) ++ (decode B l ++ a) =
        d ++ (decode B r ++ decode B l ++ a) by simp only [append_assoc],
        rotate_append_length_eq, decode_append, decode_append, decode_cons, decode_nil,
        append_nil, ← hab]
      simp only [append_assoc]
    · have ht : l ++ c :: r = (l ++ [c]) ++ r := by simp
      rw [ht]
      simpa only [append_assoc] using (isRotated_append (l := l ++ [c]) (l' := r))

private noncomputable def parseOne (B : Language α) (w : List α) : List (Codeword B) :=
  open Classical in
  if h : ∃ v : List (Codeword B), decode B v = w then Classical.choose h else []

/-- At most `b` codeword lists represent all cyclic parses of the given word. -/
theorem cyclic_decode_representatives (hB : IsPrefixCode B) {b : ℕ} (hb : 0 < b)
    (hLen : ∀ c ∈ B, List.length c ≤ b) (u : List α) :
    ∃ V : List (List (Codeword B)), V.length ≤ b ∧
      ∀ v : List (Codeword B), (decode B v).IsRotated u → ∃ w ∈ V, v.IsRotated w := by
  classical
  let V := (List.range b).map fun k => parseOne B (u.rotate k)
  refine ⟨V, by simp [V], ?_⟩
  intro v h
  obtain ⟨k, hk, w, hw, hrot⟩ := bounded_rotate_decode hb hLen h
  have he : ∃ v : List (Codeword B), decode B v = u.rotate k := ⟨w, hw⟩
  have hp : parseOne B (u.rotate k) = w := by
    unfold parseOne
    rw [dite_eq_left he]
    exact hB.decode_injective ((Classical.choose_spec he).trans hw.symm)
  exact ⟨w, hp ▸ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩ : parseOne B (u.rotate k) ∈ V), hrot⟩

end StarHeight
