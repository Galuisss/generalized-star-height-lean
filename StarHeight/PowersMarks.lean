module

public import StarHeight.PowersGeometry
public import Mathlib.Data.Int.Interval

@[expose] public section

namespace StarHeight.Powers

open OAI.GeneralizedStarHeight LocalMarkers

variable {α : Type*}

/-- The hypotheses on the fixed list of periodic representatives. -/
structure Representatives (C : Set (List α)) : Prop where
  primitive : ∀ c ∈ C, Primitive c
  distinct : ∀ c ∈ C, ∀ d ∈ C, CyclicShifts c d → c = d

/-- A maximal match of a phased repetition in a finite word window. -/
@[ext]
structure Mark (C : Set (List α)) (L : ℕ) (f : ℤ → α) (left right : ℤ) where
  start : ℤ
  stop : ℤ
  word : List α
  word_mem : word ∈ C
  word_pos : 0 < word.length
  phase : ℤ
  phase_nonneg : 0 ≤ phase
  phase_lt : phase < word.length
  start_le : left ≤ start
  stop_le : stop ≤ right
  long : (L : ℤ) ≤ stop - start
  agrees : AgreesOn f (repetition word word_pos phase) start stop
  left_max : start = left ∨ f (start - 1) ≠ repetition word word_pos phase (start - 1)
  right_max : stop = right ∨ f stop ≠ repetition word word_pos phase stop

namespace Mark

variable {C : Set (List α)} {L : ℕ} {f : ℤ → α} {left right : ℤ}

noncomputable def pattern (R : Mark C L f left right) : ℤ → α :=
  repetition R.word R.word_pos R.phase

theorem pattern_periodic (R : Mark C L f left right) :
    Function.Periodic R.pattern (R.word.length : ℤ) :=
  repetition_periodic _ _ _

theorem word_phase_eq (hC : Representatives C)
    {R S : Mark C L f left right} (h : R.pattern = S.pattern) :
    R.word = S.word ∧ R.phase = S.phase := by
  have hR := hC.primitive R.word R.word_mem
  have hS := hC.primitive S.word S.word_mem
  have hw : R.word = S.word :=
    hC.distinct R.word R.word_mem S.word S.word_mem
      (repetition_eq_cyclicShifts hR hS R.phase S.phase h)
  refine ⟨hw, ?_⟩
  have hshift :
      repetition R.word hR.1 R.phase = repetition R.word hR.1 S.phase := by
    change repetition R.word R.word_pos R.phase = repetition S.word S.word_pos S.phase at h
    rw [h]
    congr 1
    exact hw.symm
  have hdvd := (repetition_shift_iff hR _ _).mp hshift
  have hlt : S.phase < R.word.length := by rw [hw]; exact S.phase_lt
  have hmodR : R.phase % (R.word.length : ℤ) = R.phase :=
    Int.emod_eq_of_lt R.phase_nonneg R.phase_lt
  have hmodS : S.phase % (R.word.length : ℤ) = S.phase :=
    Int.emod_eq_of_lt S.phase_nonneg hlt
  have hc : S.phase ≡ R.phase [ZMOD R.word.length] := Int.modEq_iff_dvd.mpr (by
    rw [← neg_sub S.phase R.phase]
    exact Int.dvd_neg.mpr hdvd)
  change S.phase % (R.word.length : ℤ) = R.phase % (R.word.length : ℤ) at hc
  rw [hmodS, hmodR] at hc
  exact hc.symm

theorem start_le_of_touch {R S : Mark C L f left right}
    (hh : S.start ≤ R.stop) (he : R.pattern = S.pattern) : S.start ≤ R.start := by
  by_contra! hs
  have hleft := S.left_max.resolve_left (by have := R.start_le; omega)
  have h := R.agrees (S.start - 1) (by omega) (by omega)
  apply hleft
  change f (S.start - 1) = S.pattern (S.start - 1)
  rw [← he]
  exact h

theorem stop_le_of_touch {R S : Mark C L f left right}
    (hh : S.start ≤ R.stop) (hs : S.stop > R.stop)
    (he : R.pattern = S.pattern) : False := by
  have hright := R.right_max.resolve_left (by have := S.stop_le; omega)
  apply hright
  change f R.stop = R.pattern R.stop
  rw [he]
  exact S.agrees R.stop hh hs

theorem eq_of_same_pattern_touch (hC : Representatives C)
    {R S : Mark C L f left right} (hR : S.start ≤ R.stop) (hS : R.start ≤ S.stop)
    (he : R.pattern = S.pattern) : R = S := by
  obtain ⟨hw, hp⟩ := word_phase_eq hC he
  apply Mark.ext
  · exact le_antisymm (start_le_of_touch hS he.symm) (start_le_of_touch hR he)
  · exact le_antisymm
      (le_of_not_gt (fun h => stop_le_of_touch hS h he.symm))
      (le_of_not_gt (fun h => stop_le_of_touch hR h he))
  · exact hw
  · exact hp

theorem overlap_lt (hC : Representatives C) {p : ℕ} (hp : 0 < p)
    {R S : Mark C L f left right} (hR : R.word.length ≤ p) (hS : S.word.length ≤ p)
    (hne : R ≠ S) : min R.stop S.stop - max R.start S.start < (p : ℤ) * p := by
  by_contra! h
  have hpZ : 0 < (p : ℤ) * p := mul_pos (by exact_mod_cast hp) (by exact_mod_cast hp)
  have h₁ : S.start ≤ R.stop := by omega
  have h₂ : R.start ≤ S.stop := by omega
  apply hne (eq_of_same_pattern_touch hC h₁ h₂ ?_)
  apply repetition_eq_of_agrees R.word_pos S.word_pos hR hS _ _ (max R.start S.start)
  intro i hi hi'
  exact (R.agrees i (by omega) (by omega)).symm.trans (S.agrees i (by omega) (by omega))

theorem start_lt_iff_stop_lt (hC : Representatives C) {p : ℕ} (hp : 0 < p)
    (hL : (p : ℤ) * p ≤ L)
    {R S : Mark C L f left right} (hR : R.word.length ≤ p) (hS : S.word.length ≤ p) :
    R.start < S.start ↔ R.stop < S.stop := by
  constructor
  · intro h
    have hlt := overlap_lt hC hp hR hS (fun he => by rw [he] at h; omega)
    have := S.long
    by_contra! he
    rw [min_eq_right he, max_eq_right h.le] at hlt
    omega
  · intro h
    have hlt := overlap_lt hC hp hR hS (fun he => by rw [he] at h; omega)
    have := R.long
    by_contra! he
    rw [min_eq_left h.le, max_eq_left he] at hlt
    omega

/-- The visible part of a mark, provided the visible part is still long enough. -/
noncomputable def clip (R : Mark C L f left right) (a b : ℤ) (ha : left ≤ a) (hb : b ≤ right)
    (hl : (L : ℤ) ≤ min b R.stop - max a R.start) : Mark C L f a b where
  start := max a R.start
  stop := min b R.stop
  word := R.word
  word_mem := R.word_mem
  word_pos := R.word_pos
  phase := R.phase
  phase_nonneg := R.phase_nonneg
  phase_lt := R.phase_lt
  start_le := le_max_left _ _
  stop_le := min_le_left _ _
  long := hl
  agrees i hi hi' := R.agrees i (by omega) (by omega)
  left_max := by
    by_cases hx : R.start ≤ a
    · exact .inl (max_eq_left hx)
    · rw [max_eq_right (le_of_not_ge hx)]
      exact .inr (R.left_max.resolve_left (by omega))
  right_max := by
    by_cases hx : b ≤ R.stop
    · exact .inl (min_eq_left hx)
    · rw [min_eq_right (le_of_not_ge hx)]
      exact .inr (R.right_max.resolve_left (by omega))

/-- Any long match in a subwindow extends to a maximal match in the ambient window. -/
theorem extend_exists {a b : ℤ} (R : Mark C L f a b) (ha : left ≤ a) (hb : b ≤ right)
    (hL : 0 ≤ (L : ℤ)) :
    ∃ S : Mark C L f left right, S.word = R.word ∧ S.phase = R.phase ∧
      max a S.start = R.start ∧ min b S.stop = R.stop := by
  classical
  let starts := (Finset.Icc left R.start).filter (fun s => AgreesOn f R.pattern s R.stop)
  have hs : R.start ∈ starts := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨ha.trans R.start_le, le_rfl⟩, R.agrees⟩
  let lo := starts.min' ⟨_, hs⟩
  have hlo : lo ∈ starts := Finset.min'_mem _ _
  have hlo_bds := Finset.mem_Icc.mp (Finset.mem_filter.mp hlo).1
  have hagree := (Finset.mem_filter.mp hlo).2
  let stops := (Finset.Icc R.stop right).filter (fun t => AgreesOn f R.pattern lo t)
  have ht : R.stop ∈ stops := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, R.stop_le.trans hb⟩, hagree⟩
  let hi := stops.max' ⟨_, ht⟩
  have hhi : hi ∈ stops := Finset.max'_mem _ _
  have hhi_bds := Finset.mem_Icc.mp (Finset.mem_filter.mp hhi).1
  have hagree' := (Finset.mem_filter.mp hhi).2
  have hlmax : lo = left ∨ f (lo - 1) ≠ R.pattern (lo - 1) := by
    by_contra! h
    have hm : lo - 1 ∈ starts := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      intro i h₁ h₂
      by_cases h₃ : i = lo - 1
      · simpa [h₃] using h.2
      · exact hagree i (by omega) h₂
    have := Finset.min'_le starts _ hm
    change lo ≤ lo - 1 at this
    omega
  have hrmax : hi = right ∨ f hi ≠ R.pattern hi := by
    by_contra! h
    have hm : hi + 1 ∈ stops := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      intro i h₁ h₂
      by_cases h₃ : i = hi
      · simpa [h₃] using h.2
      · exact hagree' i h₁ (by omega)
    have := Finset.le_max' stops _ hm
    change hi + 1 ≤ hi at this
    omega
  refine ⟨{
    start := lo
    stop := hi
    word := R.word
    word_mem := R.word_mem
    word_pos := R.word_pos
    phase := R.phase
    phase_nonneg := R.phase_nonneg
    phase_lt := R.phase_lt
    start_le := hlo_bds.1
    stop_le := hhi_bds.2
    long := by have := R.long; omega
    agrees := hagree'
    left_max := hlmax
    right_max := hrmax }, rfl, rfl, ?_, ?_⟩
  · change max a lo = R.start
    rcases R.left_max with h | h
    · rw [h, max_eq_left (h ▸ hlo_bds.2)]
    · have he : lo = R.start := by
        by_contra hne
        apply h
        exact hagree' (R.start - 1) (by omega) (by have := R.long; omega)
      rw [he, max_eq_right R.start_le]
  · change min b hi = R.stop
    rcases R.right_max with h | h
    · rw [h, min_eq_left (h ▸ hhi_bds.1)]
    · have he : hi = R.stop := by
        by_contra hne
        apply h
        exact hagree' R.stop (by have := R.long; omega) (by omega)
      rw [he, min_eq_right R.stop_le]

end Mark

end StarHeight.Powers
