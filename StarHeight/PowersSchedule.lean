module

public import StarHeight.PowersBuild
public import StarHeight.PowersGaps

@[expose] public section

namespace StarHeight.Powers
open OAI.GeneralizedStarHeight WordIntervals PeriodicTemplates
open scoped Computability

variable {α M : Type*} [Monoid M] [Finite M]
variable {C : Set (List α)} {L p m N : ℕ} {f : ℤ → α} {left right : ℤ}
variable {B : Bounds C L p} {S : BinarySumScheme M m} {T : FreeMonoid α →* M}
variable {x : State M} {U : ℤ → State M}

def visibleBound (L N : ℕ) : ℕ := N * (L + 2)

def margin (p L N : ℕ) : ℕ := 2 * (p * p) + p * visibleBound L N

def largeThreshold (p L N : ℕ) : ℕ := p * (2 * visibleBound L N) + 4 * (p * p) + 1

def factorBound (B p L N : ℕ) : ℕ := B + 2 * margin p L N

structure SplitCore (B : Bounds C L p) (S : BinarySumScheme M m) (T : FreeMonoid α →* M)
    (U : ℤ → State M) (R : Mark C L f left right) (N : ℕ) where
  leftCopies : ℕ
  rightCopies : ℕ
  blocks : ℕ
  leftCopies_min : L ≤ leftCopies
  leftCopies_max : leftCopies < visibleBound L N
  rightCopies_min : L ≤ rightCopies
  rightCopies_max : rightCopies < visibleBound L N
  total : R.coreCopies B = leftCopies + N * blocks + rightCopies
  testP : cutLeft S (monoidPeriod M) (U (R.coreLeft p)) leftCopies
  testQ : cutRight S (monoidPeriod M) (T (FreeMonoid.ofList R.word)) (U (R.coreRight p)) rightCopies

namespace SplitCore

variable {R : Mark C L f left right}

theorem exists_of_large (F : Follows B f left right S T x U)
    (hm : 0 < m) (hN : monoidPeriod M * m ∣ N) (hNpos : 0 < N)
    (h : (largeThreshold p L N : ℤ) ≤ R.stop - R.start) :
    Nonempty (SplitCore B S T U R N) := by
  have hR := Mark.coreRight_range B R
  have hL := Mark.coreLeft_range B R
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast B.pos
  have hpp : (p : ℤ) ≤ (p : ℤ) * p := by nlinarith
  have he := (Mark.coreCopies_spec B R).1
  have hp' : (R.word.length : ℤ) ≤ p := by exact_mod_cast B.length_le R.word R.word_mem
  have hLarge : (p : ℤ) * (2 * (visibleBound L N : ℤ)) + 4 * ((p : ℤ) * p) + 1 ≤ R.stop - R.start := by
    exact_mod_cast h
  have hn' : 2 * visibleBound L N ≤ R.coreCopies B := by
    by_contra! hn
    have hnZ : (R.coreCopies B : ℤ) < 2 * (visibleBound L N : ℤ) := by exact_mod_cast hn
    have hlt : (p : ℤ) * (R.coreCopies B : ℤ) < p * (2 * (visibleBound L N : ℤ)) := by gcongr
    have hle : (R.word.length : ℤ) * (R.coreCopies B : ℤ) ≤ p * (R.coreCopies B : ℤ) := by gcongr
    omega
  obtain ⟨s, q, k, hs, hs', hq, hq', htot, hP, hQ⟩ :=
    cut_complete S monoidPeriod_pos hm hN hNpos (T (FreeMonoid.ofList R.word))
      (U (R.coreLeft p)) L _ hn'
  rw [← F.core R] at hQ
  exact ⟨⟨s, q, k, hs, hs', hq, hq', htot, hP, hQ⟩⟩

variable (D : SplitCore B S T U R N)

noncomputable def before : ℤ := R.coreLeft p + (R.word.length : ℤ) * D.leftCopies

noncomputable def after : ℤ := R.coreRight p - (R.word.length : ℤ) * D.rightCopies

theorem before_le_after : D.before ≤ D.after := by
  have he := (Mark.coreCopies_spec B R).1
  rw [D.total, Nat.cast_add, Nat.cast_add, mul_add, mul_add] at he
  have hN : 0 ≤ (R.word.length : ℤ) * ((N * D.blocks : ℕ) : ℤ) := by positivity
  dsimp [before, after]
  omega

theorem left_le_before : R.coreLeft p ≤ D.before := by
  have h : 0 ≤ (R.word.length : ℤ) * D.leftCopies := by positivity
  dsimp [before]
  omega

theorem after_le_right : D.after ≤ R.coreRight p := by
  have h : 0 ≤ (R.word.length : ℤ) * D.rightCopies := by positivity
  dsimp [after]
  omega

theorem leftBound : left ≤ D.before :=
  R.start_le.trans ((Mark.coreLeft_range B R).1.trans D.left_le_before)

theorem rightBound : D.after ≤ right :=
  D.after_le_right.trans ((Mark.coreRight_range B R).1.trans R.stop_le)

theorem before_aligned : R.Aligned D.before := by
  have h := Mark.coreLeft_aligned R p
  unfold Mark.Aligned before at *
  rw [show R.coreLeft p + (R.word.length : ℤ) * D.leftCopies - R.phase =
    R.coreLeft p - R.phase + (R.word.length : ℤ) * D.leftCopies by omega]
  exact dvd_add h (dvd_mul_right _ _)

theorem after_aligned : R.Aligned D.after := by
  have h := Mark.coreRight_aligned R p
  unfold Mark.Aligned after at *
  rw [show R.coreRight p - (R.word.length : ℤ) * D.rightCopies - R.phase =
    R.coreRight p - R.phase - (R.word.length : ℤ) * D.rightCopies by omega]
  exact dvd_sub h (dvd_mul_right _ _)

theorem stopPlan : StopPlan p S U f C L left right D.before (some R) :=
  .cut R D.leftCopies D.leftCopies_min (D.before_le_after.trans D.after_le_right) D.before_aligned
    (by simp [before]) D.testP

theorem startPlan : StartPlan p S T U f C L left right D.after (some R) :=
  .cut R D.rightCopies D.rightCopies_min (D.left_le_before.trans D.before_le_after) D.after_aligned
    (by simp [after]) D.testQ

theorem margin_before : D.before - R.start ≤ (margin p L N : ℤ) := by
  have hR := Mark.coreLeft_range B R
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast B.pos
  have hpp : (p : ℤ) ≤ (p : ℤ) * p := by nlinarith
  have hpre := D.leftCopies_max
  have hlen : (R.word.length : ℤ) ≤ p := by exact_mod_cast B.length_le R.word R.word_mem
  have hmul : (R.word.length : ℤ) * D.leftCopies ≤ p * (visibleBound L N : ℤ) := by gcongr
  unfold before margin
  push_cast
  omega

theorem margin_after : R.stop - D.after ≤ (margin p L N : ℤ) := by
  have hR := Mark.coreRight_range B R
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast B.pos
  have hpp : (p : ℤ) ≤ (p : ℤ) * p := by nlinarith
  have hpre := D.rightCopies_max
  have hlen : (R.word.length : ℤ) ≤ p := by exact_mod_cast B.length_le R.word R.word_mem
  have hmul : (R.word.length : ℤ) * D.rightCopies ≤ p * (visibleBound L N : ℤ) := by gcongr
  unfold after margin
  push_cast
  omega

theorem padding {K : ℕ} :
    piece f D.before D.after ∈ (ordinaryLanguage B S T K none none + paddingLanguage C N)∗ := by
  have h₁ := D.left_le_before
  have h₂ := D.after_le_right
  obtain ⟨k, hlen, hword⟩ := Mark.aligned_wordPower B R
    ((Mark.coreLeft_range B R).1.trans h₁) (h₂.trans (Mark.coreRight_range B R).1)
    D.before_le_after D.before_aligned D.after_aligned
  have hE := (Mark.coreCopies_spec B R).1
  rw [D.total, Nat.cast_add, Nat.cast_add, mul_add, mul_add] at hE
  have hk : k = N * D.blocks := by
    have h : (R.word.length : ℤ) * k = (R.word.length : ℤ) * ((N * D.blocks : ℕ) : ℤ) := by
      dsimp [before, after] at hlen
      omega
    have hn : (R.word.length : ℤ) ≠ 0 := by have := R.word_pos; omega
    exact_mod_cast mul_left_cancel₀ hn h
  rw [hword, hk, ← wordPower_mul, wordPower_replicate]
  apply Language.join_mem_kstar
  intro v hv
  exact .inr ⟨R.word, R.word_mem, (List.mem_replicate.mp hv).2⟩

end SplitCore

end StarHeight.Powers
