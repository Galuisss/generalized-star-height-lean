module

public import StarHeight.PowersMarks

@[expose] public section

namespace StarHeight.Powers
open OAI.GeneralizedStarHeight LocalMarkers WordIntervals PeriodicTemplates

variable {α : Type*} {C : Set (List α)} {L p : ℕ}

structure Bounds (C : Set (List α)) (L p : ℕ) : Prop where
  words : Representatives C
  pos : 0 < p
  length_le : ∀ c ∈ C, c.length ≤ p
  long : (4 : ℤ) * ((p : ℤ) * p) < L

namespace Mark

variable {f : ℤ → α} {left right : ℤ}

def Aligned (R : Mark C L f left right) (x : ℤ) : Prop :=
  (R.word.length : ℤ) ∣ x - R.phase

theorem pattern_at_aligned (B : Bounds C L p) (R : Mark C L f left right) {x : ℤ}
    (h : R.Aligned x) : R.pattern = repetition R.word R.word_pos x := by
  exact (repetition_shift_iff (B.words.primitive R.word R.word_mem) R.phase x).mpr h

/-- A possible common boundary of a left and a right marked interval. -/
def Shared (R S : Mark C L f left right) (x : ℤ) : Prop :=
  R.start < S.start ∧ S.start ≤ x ∧ x ≤ R.stop ∧ R.Aligned x ∧ S.Aligned x

theorem overlap_bound (B : Bounds C L p) {R S : Mark C L f left right} (h : R ≠ S) :
    min R.stop S.stop - max R.start S.start < (p : ℤ) * p :=
  overlap_lt B.words B.pos (B.length_le R.word R.word_mem) (B.length_le S.word S.word_mem) h

theorem start_lt_stop_lt (B : Bounds C L p) {R S : Mark C L f left right} (h : R.start < S.start) :
    R.stop < S.stop :=
  (start_lt_iff_stop_lt B.words B.pos (by have := B.long; nlinarith)
    (B.length_le R.word R.word_mem) (B.length_le S.word S.word_mem)).mp h

theorem eq_of_start (B : Bounds C L p) {R S : Mark C L f left right} (h : R.start = S.start) :
    R = S := by
  by_contra hn
  have ho := overlap_bound B hn
  have hR := R.long
  have hS := S.long
  have hp := B.long
  omega

theorem overlap_of_lt (B : Bounds C L p) {R S : Mark C L f left right} (h : R.start < S.start) :
    R.stop - S.start < (p : ℤ) * p := by
  have he := start_lt_stop_lt B h
  have hne : R ≠ S := fun h' => by rw [h'] at h; omega
  have ho := overlap_bound B hne
  rwa [min_eq_left he.le, max_eq_right h.le] at ho

/-- If two marks touch or overlap, a third long mark cannot lie between them. -/
theorem no_between (B : Bounds C L p) {R S T : Mark C L f left right}
    (hRS : R.start < S.start) (hST : S.start < T.start) (hRT : T.start ≤ R.stop) : False := by
  have h₁ := overlap_of_lt B hRS
  have h₂ := overlap_of_lt B hST
  have hl := S.long
  have hp := B.long
  omega

theorem shared_right_mark_unique (B : Bounds C L p) {R S T : Mark C L f left right} {x y : ℤ}
    (hx : Shared R S x) (hy : Shared R T y) : S = T := by
  rcases lt_trichotomy S.start T.start with h | h | h
  · exact (no_between B hx.1 h (hy.2.1.trans hy.2.2.1)).elim
  · exact eq_of_start B h
  · exact (no_between B hy.1 h (hx.2.1.trans hx.2.2.1)).elim

theorem shared_left_mark_unique (B : Bounds C L p) {R S T : Mark C L f left right} {x y : ℤ}
    (hx : Shared R T x) (hy : Shared S T y) : R = S := by
  rcases lt_trichotomy R.start S.start with h | h | h
  · exact (no_between B h hy.1 (hx.2.1.trans hx.2.2.1)).elim
  · exact eq_of_start B h
  · exact (no_between B h hx.1 (hy.2.1.trans hy.2.2.1)).elim

theorem shared_pos_unique (B : Bounds C L p) {R S : Mark C L f left right} {x y : ℤ}
    (hx : Shared R S x) (hy : Shared R S y) : x = y := by
  have impossible (x y : ℤ) (hx : Shared R S x) (hy : Shared R S y) (hlt : x < y) : False := by
    have hr : Function.Periodic R.pattern (y - x) := by
      have h := dvd_sub hy.2.2.2.1 hx.2.2.2.1
      rw [show y - R.phase - (x - R.phase) = y - x by omega] at h
      obtain ⟨k, hk⟩ := h
      rw [hk, mul_comm]
      exact R.pattern_periodic.int_mul k
    have hs : Function.Periodic S.pattern (y - x) := by
      have h := dvd_sub hy.2.2.2.2 hx.2.2.2.2
      rw [show y - S.phase - (x - S.phase) = y - x by omega] at h
      obtain ⟨k, hk⟩ := h
      rw [hk, mul_comm]
      exact S.pattern_periodic.int_mul k
    have he : R.pattern = S.pattern := by
      funext i
      rw [periodic_remainder hr x i, periodic_remainder hs x i]
      have h₁ := Int.emod_nonneg (i - x) (by omega : y - x ≠ 0)
      have h₂ := Int.emod_lt_of_pos (i - x) (by omega : 0 < y - x)
      have hR := hx.1
      have hlR := hy.2.2.1
      have hlS := hx.2.1
      have hlS' := start_lt_stop_lt B hR
      exact (R.agrees _ (by omega) (by omega)).symm.trans (S.agrees _ (by omega) (by omega))
    have heq := eq_of_same_pattern_touch B.words (hx.2.1.trans hx.2.2.1)
      (by have := S.long; have := hx.1; omega) he
    have hlt' := hx.1
    rw [heq] at hlt'
    omega
  rcases lt_trichotomy x y with h | h | h
  · exact (impossible x y hx hy h).elim
  · exact h
  · exact (impossible y x hy hx h).elim

/-- The first aligned position at or after `a`. -/
def alignUp (R : Mark C L f left right) (a : ℤ) : ℤ :=
  a + (R.phase - a) % (R.word.length : ℤ)

/-- The last aligned position at or before `b`. -/
def alignDown (R : Mark C L f left right) (b : ℤ) : ℤ :=
  b - (b - R.phase) % (R.word.length : ℤ)

theorem alignUp_range (R : Mark C L f left right) (a : ℤ) :
    a ≤ R.alignUp a ∧ R.alignUp a < a + R.word.length := by
  have hpos : 0 < (R.word.length : ℤ) := by exact_mod_cast R.word_pos
  have := Int.emod_nonneg (R.phase - a) (ne_of_gt hpos)
  have := Int.emod_lt_of_pos (R.phase - a) hpos
  unfold alignUp
  omega

theorem alignDown_range (R : Mark C L f left right) (b : ℤ) :
    R.alignDown b ≤ b ∧ b - (R.word.length : ℤ) < R.alignDown b := by
  have hpos : 0 < (R.word.length : ℤ) := by exact_mod_cast R.word_pos
  have := Int.emod_nonneg (b - R.phase) (ne_of_gt hpos)
  have := Int.emod_lt_of_pos (b - R.phase) hpos
  unfold alignDown
  omega

theorem alignUp_aligned (R : Mark C L f left right) (a : ℤ) : R.Aligned (R.alignUp a) := by
  refine ⟨-((R.phase - a) / (R.word.length : ℤ)), ?_⟩
  have h := Int.emod_add_mul_ediv (R.phase - a) (R.word.length : ℤ)
  rw [Int.mul_neg]
  unfold alignUp
  omega

theorem alignDown_aligned (R : Mark C L f left right) (b : ℤ) : R.Aligned (R.alignDown b) := by
  refine ⟨(b - R.phase) / (R.word.length : ℤ), ?_⟩
  have := Int.emod_add_mul_ediv (b - R.phase) (R.word.length : ℤ)
  unfold alignDown
  omega

noncomputable def coreLeft (R : Mark C L f left right) (p : ℕ) : ℤ :=
  open Classical in
  if h : ∃ x, ∃ S, Shared S R x then Classical.choose h
  else R.alignUp (R.start + (p : ℤ) * p)

noncomputable def coreRight (R : Mark C L f left right) (p : ℕ) : ℤ :=
  open Classical in
  if h : ∃ x, ∃ S, Shared R S x then Classical.choose h
  else R.alignDown (R.stop - (p : ℤ) * p)

theorem coreLeft_eq_shared (B : Bounds C L p) {R S : Mark C L f left right} {i : ℤ}
    (h : Shared S R i) : R.coreLeft p = i := by
  classical
  have he : ∃ x, ∃ S, Shared S R x := ⟨i, S, h⟩
  rw [coreLeft, dite_eq_left he]
  obtain ⟨S', h'⟩ := Classical.choose_spec he
  rw [shared_left_mark_unique B h' h] at h'
  exact shared_pos_unique B h' h

theorem coreRight_eq_shared (B : Bounds C L p) {R S : Mark C L f left right} {i : ℤ}
    (h : Shared R S i) : R.coreRight p = i := by
  classical
  have he : ∃ x, ∃ S, Shared R S x := ⟨i, S, h⟩
  rw [coreRight, dite_eq_left he]
  obtain ⟨S', h'⟩ := Classical.choose_spec he
  rw [shared_right_mark_unique B h' h] at h'
  exact shared_pos_unique B h' h

theorem coreLeft_aligned (R : Mark C L f left right) (p : ℕ) : R.Aligned (R.coreLeft p) := by
  classical
  unfold coreLeft
  split
  · rename_i h
    obtain ⟨S, hs⟩ := Classical.choose_spec h
    exact hs.2.2.2.2
  · exact R.alignUp_aligned _

theorem coreRight_aligned (R : Mark C L f left right) (p : ℕ) : R.Aligned (R.coreRight p) := by
  classical
  unfold coreRight
  split
  · rename_i h
    obtain ⟨S, hs⟩ := Classical.choose_spec h
    exact hs.2.2.2.1
  · exact R.alignDown_aligned _

theorem coreLeft_range (B : Bounds C L p) (R : Mark C L f left right) :
    R.start ≤ R.coreLeft p ∧ R.coreLeft p < R.start + (p : ℤ) * p + p := by
  classical
  unfold coreLeft
  split
  · rename_i h
    obtain ⟨S, hs⟩ := Classical.choose_spec h
    have hl := overlap_of_lt B hs.1
    exact ⟨hs.2.1, by have := hs.2.2.1; omega⟩
  · have h := R.alignUp_range (R.start + (p : ℤ) * p)
    have hb : (R.word.length : ℤ) ≤ p := by exact_mod_cast B.length_le R.word R.word_mem
    have hp0 : 0 ≤ (p : ℤ) * p := mul_nonneg (by omega) (by omega)
    exact ⟨by omega, by omega⟩

theorem coreRight_range (B : Bounds C L p) (R : Mark C L f left right) :
    R.coreRight p ≤ R.stop ∧ R.stop - (p : ℤ) * p - p < R.coreRight p := by
  classical
  unfold coreRight
  split
  · rename_i h
    obtain ⟨S, hs⟩ := Classical.choose_spec h
    have hl := overlap_of_lt B hs.1
    exact ⟨hs.2.2.1, by have := hs.2.1; omega⟩
  · have h := R.alignDown_range (R.stop - (p : ℤ) * p)
    have hb : (R.word.length : ℤ) ≤ p := by exact_mod_cast B.length_le R.word R.word_mem
    have hp0 : 0 ≤ (p : ℤ) * p := mul_nonneg (by omega) (by omega)
    exact ⟨by omega, by omega⟩

/-- A cut with long evidence on both sides is in the interior of the core. -/
theorem inside_core_of_evidence (B : Bounds C L p) {R : Mark C L f left right} {i : ℤ}
    (hl : R.start + L ≤ i) (hr : i + L ≤ R.stop) : R.coreLeft p < i ∧ i < R.coreRight p := by
  have ha := coreLeft_range B R
  have hb := coreRight_range B R
  have hL := B.long
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast B.pos
  have hpp : (p : ℤ) ≤ p * p := by nlinarith
  omega


theorem core_pos (B : Bounds C L p) (R : Mark C L f left right) :
    R.coreLeft p < R.coreRight p := by
  have ha := coreLeft_range B R
  have hb := coreRight_range B R
  have hL := B.long
  have hl := R.long
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast B.pos
  have hpp : (p : ℤ) ≤ p * p := by nlinarith
  omega

theorem core_disjoint (B : Bounds C L p) {R S : Mark C L f left right}
    (h : R.start < S.start) : R.coreRight p ≤ S.coreLeft p := by
  by_cases ho : R.stop < S.start
  · have hr := coreRight_range B R
    have hs := coreLeft_range B S
    omega
  by_cases hshared : ∃ i, Shared R S i
  · obtain ⟨i, hi⟩ := hshared
    rw [coreRight_eq_shared B hi, coreLeft_eq_shared B hi]
  have hright : ¬ ∃ i, ∃ T, Shared R T i := by
    rintro ⟨i, T, ht⟩
    rcases lt_trichotomy T.start S.start with h' | h' | h'
    · exact no_between B ht.1 h' (le_of_not_gt ho)
    · exact hshared ⟨i, eq_of_start B h' ▸ ht⟩
    · exact no_between B h h' (ht.2.1.trans ht.2.2.1)
  have hleft : ¬ ∃ i, ∃ T, Shared T S i := by
    rintro ⟨i, T, ht⟩
    rcases lt_trichotomy T.start R.start with h' | h' | h'
    · exact no_between B h' h (ht.2.1.trans ht.2.2.1)
    · exact hshared ⟨i, eq_of_start B h' ▸ ht⟩
    · exact no_between B h' ht.1 (le_of_not_gt ho)
  rw [coreRight, dite_eq_right hright, coreLeft, dite_eq_right hleft]
  have h₁ := (R.alignDown_range (R.stop - (p : ℤ) * p)).1
  have h₂ := (S.alignUp_range (S.start + (p : ℤ) * p)).1
  have hoverlap := overlap_of_lt B h
  have hp0 : 0 ≤ (p : ℤ) * p := mul_nonneg (by omega) (by omega)
  omega

theorem aligned_wordPower (B : Bounds C L p) (R : Mark C L f left right)
    {a b : ℤ} (ha : R.start ≤ a) (hb : b ≤ R.stop) (hab : a ≤ b)
    (haa : R.Aligned a) (hba : R.Aligned b) :
    ∃ k : ℕ, b - a = (R.word.length : ℤ) * k ∧ piece f a b = wordPower R.word k := by
  have hd := dvd_sub hba haa
  rw [show b - R.phase - (a - R.phase) = b - a by omega] at hd
  obtain ⟨k, hk⟩ := hd
  have hk0 : 0 ≤ k := by
    by_contra! hn
    have hpos : (0 : ℤ) < R.word.length := by exact_mod_cast R.word_pos
    have hneg := mul_neg_of_pos_of_neg hpos hn
    omega
  have hk' := Int.toNat_of_nonneg hk0
  refine ⟨k.toNat, by rwa [hk'], ?_⟩
  have he : AgreesOn f (repetition R.word R.word_pos a) a b := by
    rw [← pattern_at_aligned B R haa]
    intro i hi hi'
    exact R.agrees i (ha.trans hi) (lt_of_lt_of_le hi' hb)
  rw [piece_congr hab he, piece, hk, ← hk', ← Nat.cast_mul, Int.toNat_natCast]
  exact repetition_wordPower _ _ _ _

theorem core_wordPower (B : Bounds C L p) (R : Mark C L f left right) :
    ∃ k : ℕ, R.coreRight p - R.coreLeft p = (R.word.length : ℤ) * k ∧
      piece f (R.coreLeft p) (R.coreRight p) = wordPower R.word k :=
  aligned_wordPower B R (coreLeft_range B R).1 (coreRight_range B R).1 (core_pos B R).le
    (coreLeft_aligned R p) (coreRight_aligned R p)

end Mark

end StarHeight.Powers
