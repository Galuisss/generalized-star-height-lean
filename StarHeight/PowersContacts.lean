module

public import StarHeight.PowersClipping
public import StarHeight.PowersTransport

@[expose] public section

namespace StarHeight.Powers.Mark

open OAI.GeneralizedStarHeight LocalMarkers WordIntervals PeriodicTemplates

variable {α : Type*} {C : Set (List α)} {L p : ℕ} {f : ℤ → α} {left right : ℤ}

/-- The two marked intervals visible at an aligned cut either coincide or
have that cut as their common core endpoint. -/
theorem contact (B : Bounds C L p) {R S : Mark C L f left right} {i : ℤ}
    (hl : R.start + (L : ℤ) ≤ i) (hr : i + (L : ℤ) ≤ S.stop)
    (hl' : i ≤ R.stop) (hr' : S.start ≤ i) (hRa : R.Aligned i) (hSa : S.Aligned i) :
    (R = S ∧ R.coreLeft p < i ∧ i < R.coreRight p) ∨ Shared R S i := by
  by_cases h : R = S
  · subst S
    exact .inl ⟨rfl, inside_core_of_evidence B hl hr⟩
  · have hlt : R.start < S.start := by
      by_contra! hge
      rcases hge.lt_or_eq with he | he
      · have ho := overlap_of_lt B he
        have hL := B.long
        have hp : 0 ≤ (p : ℤ) * p := mul_nonneg (by omega) (by omega)
        omega
      · exact h (eq_of_start B he.symm)
    exact .inr ⟨hlt, hr', hl', hRa, hSa⟩

theorem contact_core_bounds (B : Bounds C L p) {R S : Mark C L f left right} {i : ℤ}
    (hl : R.start + (L : ℤ) ≤ i) (hr : i + (L : ℤ) ≤ S.stop)
    (hl' : i ≤ R.stop) (hr' : S.start ≤ i) (hRa : R.Aligned i) (hSa : S.Aligned i) :
    S.coreLeft p ≤ i ∧ i ≤ R.coreRight p := by
  rcases contact B hl hr hl' hr' hRa hSa with ⟨rfl, h₁, h₂⟩ | h
  · exact ⟨h₁.le, h₂.le⟩
  · rw [coreLeft_eq_shared B h, coreRight_eq_shared B h]
    simp

/-- A long aligned power belongs to a maximal mark of its representative. -/
theorem covering_power (C : Set (List α)) {c : List α}
    (hc : c ∈ C) (hc' : 0 < c.length) {a b : ℤ} (ha : left ≤ a) (hb : b ≤ right) (hab : a ≤ b)
    {k : ℕ} (hk : (L : ℤ) ≤ b - a) (h : piece f a b = wordPower c k) :
    ∃ R : Mark C L f left right, R.word = c ∧ R.start ≤ a ∧ b ≤ R.stop ∧ R.Aligned a ∧ R.Aligned b := by
  have hlen : b - a = (c.length : ℤ) * k := by
    have he := congrArg List.length h
    rw [length_wordPower] at he
    have := length_piece (f := f) hab
    exact this.symm.trans (by exact_mod_cast he)
  have hp : piece (repetition c hc' a) a b = wordPower c k := by
    unfold piece
    rw [hlen, ← Nat.cast_mul, Int.toNat_natCast]
    exact repetition_wordPower _ _ _ _
  obtain ⟨T⟩ := WindowTranslation.of_piece_eq hab hab (h.trans hp.symm)
  have hT : T.shift = 0 := by have := T.left_eq; omega
  have hagree : AgreesOn f (repetition c hc' a) a b := by
    intro i hi hi'
    simpa [hT] using (T.agrees i hi hi').symm
  have hphase : repetition c hc' (a % (c.length : ℤ)) = repetition c hc' a := by
    funext i
    simpa only [Int.add_zero] using WindowTranslation.repetition_translate c hc' a 0 i
  let seed : Mark C L f a b := {
    start := a
    stop := b
    word := c
    word_mem := hc
    word_pos := hc'
    phase := a % (c.length : ℤ)
    phase_nonneg := Int.emod_nonneg _ (by omega)
    phase_lt := Int.emod_lt_of_pos _ (by omega)
    start_le := le_rfl
    stop_le := le_rfl
    long := hk
    agrees := by rw [hphase]; exact hagree
    left_max := .inl rfl
    right_max := .inl rfl }
  obtain ⟨R, hword, hph, hstart, hstop⟩ := extend_exists seed ha hb (by omega)
  change R.word = c at hword
  change R.phase = a % (c.length : ℤ) at hph
  change max a R.start = a at hstart
  change min b R.stop = b at hstop
  have halign : (c.length : ℤ) ∣ a - a % (c.length : ℤ) := by
    refine ⟨a / (c.length : ℤ), ?_⟩
    have := Int.emod_add_mul_ediv a (c.length : ℤ)
    omega
  refine ⟨R, hword, by omega, by omega, ?_, ?_⟩
  · simpa only [Aligned, hword, hph] using halign
  · unfold Aligned
    rw [hword, hph, ← show b - a + (a - a % (c.length : ℤ)) = b - a % (c.length : ℤ) by omega]
    exact dvd_add ⟨k, hlen⟩ halign

/-- If a core intersects a factor with supported cuts, its mark is visible in
that factor. The hypotheses give the mark on the inner side of either cut. -/
theorem visible_of_core_intersection (B : Bounds C L p) {a b : ℤ}
    (hleft : a = left ∨ ∃ I : Mark C L f left right, Visible a b I ∧
      I.start ≤ a ∧ I.coreLeft p ≤ a)
    (hright : b = right ∨ ∃ I : Mark C L f left right, Visible a b I ∧
      b ≤ I.stop ∧ b ≤ I.coreRight p)
    {R : Mark C L f left right} (ha : a < R.coreRight p) (hb : R.coreLeft p < b) :
    Visible a b R := by
  unfold Visible
  have hR := R.long
  by_cases hl : R.start < a
  · rcases hleft with he | ⟨I, hI, hIa, hIc⟩
    · have := R.start_le
      omega
    · have hle : I.start ≤ R.start := by
        by_contra! h
        have ht := core_disjoint B h
        omega
      have hs : I.stop ≤ R.stop := hle.lt_or_eq.elim
        (fun he => (start_lt_stop_lt B he).le) (fun he => by rw [eq_of_start B he])
      unfold Visible at hI
      omega
  by_cases hr : b < R.stop
  · rcases hright with he | ⟨I, hI, hIb, hIc⟩
    · have := R.stop_le
      omega
    · have hle : R.start ≤ I.start := by
        by_contra! h
        have ht := core_disjoint B h
        omega
      unfold Visible at hI
      omega
  omega

end StarHeight.Powers.Mark
