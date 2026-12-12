module

public import StarHeight.PowersCores

@[expose] public section

namespace StarHeight.Powers

open OAI.GeneralizedStarHeight LocalMarkers WordIntervals

variable {α : Type*} {C : Set (List α)} {L p : ℕ}
variable {f g : ℤ → α} {a b a' b' : ℤ}

/-- Two occurrences of the same finite word, with a translation of positions. -/
structure WindowTranslation (f g : ℤ → α) (a b a' b' : ℤ) where
  shift : ℤ
  left_eq : a + shift = a'
  right_eq : b + shift = b'
  agrees (i : ℤ) (hi : a ≤ i) (hi' : i < b) : g (i + shift) = f i

namespace WindowTranslation

def symm (T : WindowTranslation f g a b a' b') : WindowTranslation g f a' b' a b where
  shift := -T.shift
  left_eq := by have := T.left_eq; omega
  right_eq := by have := T.right_eq; omega
  agrees i hi hi' := by
    have he := T.agrees (i - T.shift) (by have := T.left_eq; omega) (by have := T.right_eq; omega)
    rw [sub_add_cancel] at he
    simpa only [sub_eq_add_neg] using he.symm

theorem of_piece_eq (hab : a ≤ b) (hab' : a' ≤ b')
    (h : piece f a b = piece g a' b') : Nonempty (WindowTranslation f g a b a' b') := by
  have hlength := congrArg List.length h
  have hlen₁ := length_piece (f := f) hab
  have hlen₂ := length_piece (f := g) hab'
  have hd : b - a = b' - a' := by omega
  refine ⟨⟨a' - a, by omega, by omega, ?_⟩⟩
  intro i hi hi'
  unfold piece at h
  rw [← hd] at h
  have he := congrFun (List.ofFn_inj.mp h) (⟨(i - a).toNat, by omega⟩ : Fin (b - a).toNat)
  change f (a + ((i - a).toNat : ℤ)) = g (a' + ((i - a).toNat : ℤ)) at he
  rw [Int.toNat_of_nonneg (by omega)] at he
  have h₁ : a + (i - a) = i := by omega
  have h₂ : a' + (i - a) = i + (a' - a) := by omega
  rw [h₁, h₂] at he
  exact he.symm

private theorem sub_shift_emod (c d z q : ℤ) :
    ((c + z) - ((d + z) % q)) % q = (c - d) % q := by
  rw [Int.sub_emod (c + z), Int.emod_emod, ← Int.sub_emod]
  rw [show c + z - (d + z) = c - d by omega]

private theorem shift_sub_emod (c d z q : ℤ) :
    (((c + z) % q) - (d + z)) % q = (c - d) % q := by
  rw [Int.sub_emod ((c + z) % q), Int.emod_emod, ← Int.sub_emod]
  rw [show c + z - (d + z) = c - d by omega]

theorem repetition_translate (c : List α) (hc : 0 < c.length) (s z i : ℤ) :
    repetition c hc ((s + z) % (c.length : ℤ)) (i + z) = repetition c hc s i := by
  unfold repetition LocalMarkers.continuation
  congr 2
  rw [sub_shift_emod]

noncomputable def mark (T : WindowTranslation f g a b a' b')
    (R : Mark C L f a b) : Mark C L g a' b' where
  start := R.start + T.shift
  stop := R.stop + T.shift
  word := R.word
  word_mem := R.word_mem
  word_pos := R.word_pos
  phase := (R.phase + T.shift) % (R.word.length : ℤ)
  phase_nonneg := Int.emod_nonneg _ (by have := R.word_pos; omega)
  phase_lt := Int.emod_lt_of_pos _ (by have := R.word_pos; omega)
  start_le := by have := R.start_le; have := T.left_eq; omega
  stop_le := by have := R.stop_le; have := T.right_eq; omega
  long := by have := R.long; omega
  agrees i hi hi' := by
    let j := i - T.shift
    have hj : j + T.shift = i := by dsimp [j]; omega
    rw [← hj, repetition_translate]
    have h₁ : R.start ≤ j := by dsimp [j]; omega
    have h₂ : j < R.stop := by dsimp [j]; omega
    exact (T.agrees j (R.start_le.trans h₁) (h₂.trans_le R.stop_le)).trans (R.agrees j h₁ h₂)
  left_max := by
    rcases R.left_max with he | he
    · exact .inl (by rw [he, T.left_eq])
    · by_cases hs : R.start = a
      · exact .inl (by rw [hs, T.left_eq])
      · right
        rw [show R.start + T.shift - 1 = (R.start - 1) + T.shift by omega, repetition_translate]
        rwa [T.agrees _ (by have := R.start_le; omega) (by
          have := R.stop_le
          have := R.long
          omega)]
  right_max := by
    rcases R.right_max with he | he
    · exact .inl (by rw [he, T.right_eq])
    · by_cases ht : R.stop = b
      · exact .inl (by rw [ht, T.right_eq])
      · right
        rw [repetition_translate, T.agrees _ (by have := R.start_le; have := R.long; omega)
          (by have := R.stop_le; omega)]
        exact he

@[simp] theorem mark_symm_mark (T : WindowTranslation f g a b a' b')
    (R : Mark C L f a b) : T.symm.mark (T.mark R) = R := by
  apply Mark.ext
  · change R.start + T.shift + -T.shift = R.start
    omega
  · change R.stop + T.shift + -T.shift = R.stop
    omega
  · rfl
  · change ((R.phase + T.shift) % (R.word.length : ℤ) + -T.shift) % (R.word.length : ℤ) = R.phase
    rw [Int.emod_add_emod]
    rw [show R.phase + T.shift + -T.shift = R.phase by omega]
    exact Int.emod_eq_of_lt R.phase_nonneg R.phase_lt

theorem mark_symm_surjective (T : WindowTranslation f g a b a' b')
    (R : Mark C L g a' b') : T.mark (T.symm.mark R) = R := by
  have h : T.symm.symm = T := by
    cases T
    simp [symm]
  simpa only [h] using mark_symm_mark T.symm R

theorem aligned_mark_iff (T : WindowTranslation f g a b a' b')
    (R : Mark C L f a b) (i : ℤ) :
    (T.mark R).Aligned (i + T.shift) ↔ R.Aligned i := by
  change (R.word.length : ℤ) ∣ i + T.shift - (R.phase + T.shift) % (R.word.length : ℤ) ↔
    (R.word.length : ℤ) ∣ i - R.phase
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, sub_shift_emod]

theorem shared_mark_iff (T : WindowTranslation f g a b a' b')
    (R Q : Mark C L f a b) (i : ℤ) :
    Mark.Shared (T.mark R) (T.mark Q) (i + T.shift) ↔ Mark.Shared R Q i := by
  change (R.start + T.shift < Q.start + T.shift ∧
    Q.start + T.shift ≤ i + T.shift ∧ i + T.shift ≤ R.stop + T.shift ∧
    (T.mark R).Aligned (i + T.shift) ∧ (T.mark Q).Aligned (i + T.shift)) ↔ _
  simp [Mark.Shared, aligned_mark_iff]

theorem coreLeft_mark (T : WindowTranslation f g a b a' b') (B : Bounds C L p)
    (R : Mark C L f a b) : (T.mark R).coreLeft p = R.coreLeft p + T.shift := by
  classical
  by_cases h : ∃ x, ∃ Q, Mark.Shared Q R x
  · obtain ⟨x, Q, hx⟩ := h
    rw [Mark.coreLeft_eq_shared B hx, Mark.coreLeft_eq_shared B
      ((shared_mark_iff T Q R x).mpr hx)]
  · have h' : ¬ ∃ x, ∃ Q, Mark.Shared Q (T.mark R) x := by
      rintro ⟨x, Q, hx⟩
      let S := T.symm.mark Q
      have hS : T.mark S = Q := mark_symm_surjective T Q
      rw [← hS, ← show (x - T.shift) + T.shift = x by omega] at hx
      exact h ⟨_, S, (shared_mark_iff T S R _).mp hx⟩
    rw [Mark.coreLeft, dite_eq_right h', Mark.coreLeft, dite_eq_right h]
    let z := R.start + (p : ℤ) * p
    change R.start + T.shift + (p : ℤ) * p +
      ((R.phase + T.shift) % (R.word.length : ℤ) - (R.start + T.shift + (p : ℤ) * p)) %
        (R.word.length : ℤ) = z + (R.phase - z) % (R.word.length : ℤ) + T.shift
    rw [show R.start + T.shift + (p : ℤ) * p = z + T.shift by dsimp [z]; omega,
      shift_sub_emod]
    omega

theorem coreRight_mark (T : WindowTranslation f g a b a' b') (B : Bounds C L p)
    (R : Mark C L f a b) : (T.mark R).coreRight p = R.coreRight p + T.shift := by
  classical
  by_cases h : ∃ x, ∃ Q, Mark.Shared R Q x
  · obtain ⟨x, Q, hx⟩ := h
    rw [Mark.coreRight_eq_shared B hx, Mark.coreRight_eq_shared B
      ((shared_mark_iff T R Q x).mpr hx)]
  · have h' : ¬ ∃ x, ∃ Q, Mark.Shared (T.mark R) Q x := by
      rintro ⟨x, Q, hx⟩
      let S := T.symm.mark Q
      have hS : T.mark S = Q := mark_symm_surjective T Q
      rw [← hS, ← show (x - T.shift) + T.shift = x by omega] at hx
      exact h ⟨_, S, (shared_mark_iff T R S _).mp hx⟩
    rw [Mark.coreRight, dite_eq_right h', Mark.coreRight, dite_eq_right h]
    let z := R.stop - (p : ℤ) * p
    change R.stop + T.shift - (p : ℤ) * p -
      ((R.stop + T.shift - (p : ℤ) * p) - (R.phase + T.shift) % (R.word.length : ℤ)) %
        (R.word.length : ℤ) = z - (z - R.phase) % (R.word.length : ℤ) + T.shift
    rw [show R.stop + T.shift - (p : ℤ) * p = z + T.shift by dsimp [z]; omega,
      sub_shift_emod]
    omega

end WindowTranslation

end StarHeight.Powers
