module

public import StarHeight.CountsRuns

/-! Counts with one unrestricted selected position. -/

@[expose] public section

open List
open scoped BigOperators Computability

namespace StarHeight

variable {A : Type*} [DecidableEq A]

/-- Insert one unrestricted position before the letter at index `j`,
or after the pattern when `j` is its length. -/
def wildcardCount (v : List A) (j : ℕ) : List A → ℕ
  | [] => 0
  | a :: w =>
    match j, v with
    | 0, v => wildcardCount v 0 w + subsequenceCount v w
    | j + 1, b :: v =>
      wildcardCount (b :: v) (j + 1) w + if b = a then wildcardCount v j w else 0
    | _ + 1, [] => 0

def wildcardTest : Option A → A → Bool
  | none, _ => true
  | some a, b => decide (a = b)

theorem wildcardCount_eq (v : List A) (j : ℕ) (w : List A) (h : j ≤ v.length) :
    wildcardCount v j w =
      subsequenceCountBy wildcardTest ((v.take j).map some ++ none :: (v.drop j).map some) w := by
  have he (p w : List A) : subsequenceCountBy wildcardTest (p.map some) w = subsequenceCount p w :=
    subsequenceWeight_map_pattern _ _ _ _
  induction w generalizing v j with
  | nil =>
    cases hl : (v.take j).map (some : A → Option A) with
    | nil => rfl
    | cons a l => rfl
  | cons a w ih =>
    cases j with
    | zero =>
      simp only [wildcardCount, List.take_zero, List.map_nil, List.nil_append, List.drop_zero,
        subsequenceCountBy_cons, wildcardTest, ↓reduceIte, he, ih _ _ h]
    | succ j =>
      cases v with
      | nil => simp at h
      | cons b v =>
        have h' : j ≤ v.length := Nat.le_of_succ_le_succ h
        simp only [wildcardCount, List.take_succ_cons, List.drop_succ_cons, List.map_cons,
          List.cons_append, subsequenceCountBy_cons, wildcardTest, decide_eq_true_eq, ih _ _ h,
          ih _ _ h']

/-- The sum of the indices of the `j`-th chosen letter. At the right
boundary use the index immediately after the input. -/
def nextIndexSum (j : ℕ) (v : List A) (w : List A) (i : ℕ) : ℕ :=
  match v, w, j with
  | [], w, _ => i + w.length
  | _ :: _, [], _ => 0
  | b :: v, a :: w, 0 =>
    nextIndexSum 0 (b :: v) w (i + 1) + if b = a then i * subsequenceCount v w else 0
  | b :: v, a :: w, j + 1 =>
    nextIndexSum (j + 1) (b :: v) w (i + 1) +
      if b = a then nextIndexSum j v w (i + 1) else 0
termination_by w.length

def prevIndexSum (j : ℕ) (v : List A) (w : List A) (i : ℕ) : ℕ :=
  match j with
  | 0 => (i - 1) * subsequenceCount v w
  | j + 1 => nextIndexSum j v w i

private theorem nextIndexSum_right (v w : List A) (i : ℕ) :
    nextIndexSum v.length v w i = (i + w.length) * subsequenceCount v w := by
  induction w generalizing v i with
  | nil => cases v <;> simp [nextIndexSum, subsequenceCount]
  | cons a w ih =>
    cases v with
    | nil => simp [nextIndexSum, subsequenceCount]
    | cons b v =>
      simp only [List.length_cons, nextIndexSum, subsequenceCount_cons]
      have h := ih (b :: v) (i + 1)
      simp only [List.length_cons] at h
      rw [h, ih v, show i + 1 + w.length = i + (w.length + 1) by omega]
      by_cases e : b = a <;> simp [e, mul_add]

private theorem nextIndexSum_cons_succ (j : ℕ) (b : A) (v : List A) (a : A)
    (w : List A) (i : ℕ) :
    nextIndexSum (j + 1) (b :: v) (a :: w) i =
      nextIndexSum (j + 1) (b :: v) w (i + 1) +
        if b = a then nextIndexSum j v w (i + 1) else 0 := by
  rw [nextIndexSum]

private theorem nextIndexSum_cons_zero (b : A) (v : List A) (a : A)
    (w : List A) (i : ℕ) :
    nextIndexSum 0 (b :: v) (a :: w) i =
      nextIndexSum 0 (b :: v) w (i + 1) + if b = a then i * subsequenceCount v w else 0 := by
  rw [nextIndexSum]

private theorem prevIndexSum_cons_succ (j : ℕ) (b : A) (v : List A) (a : A)
    (w : List A) (i : ℕ) :
    prevIndexSum (j + 1) (b :: v) (a :: w) i =
      prevIndexSum (j + 1) (b :: v) w (i + 1) +
        if b = a then prevIndexSum j v w (i + 1) else 0 := by
  cases j <;> simp [prevIndexSum, nextIndexSum_cons_zero, nextIndexSum_cons_succ]

theorem wildcardCount_gap (j : ℕ) (v w : List A) (i : ℕ)
    (hj : j ≤ v.length) (hi : 0 < i) :
    wildcardCount v j w + subsequenceCount v w + prevIndexSum j v w i =
      nextIndexSum j v w i := by
  induction w generalizing v j i with
  | nil =>
    cases v with
    | nil =>
      have : j = 0 := by simp at hj; omega
      subst j
      simp [wildcardCount, subsequenceCount, prevIndexSum, nextIndexSum]
      omega
    | cons b v =>
      cases j <;> simp [wildcardCount, subsequenceCount, prevIndexSum, nextIndexSum]
  | cons a w ih =>
    cases v with
    | nil =>
      have ej : j = 0 := by simp at hj; omega
      subst j
      have he := ih 0 [] (i + 1) (by simp) (by omega)
      simp only [subsequenceCount, subsequenceCountBy_nil_pattern, prevIndexSum,
        nextIndexSum, Nat.add_sub_cancel] at he
      simp only [wildcardCount, subsequenceCount, subsequenceCountBy_nil_pattern,
        prevIndexSum, nextIndexSum, List.length_cons, mul_one]
      omega
    | cons b v =>
      cases j with
      | zero =>
        have e := ih 0 (b :: v) (i + 1) hj (by omega)
        simp only [prevIndexSum, Nat.add_sub_cancel] at e
        rw [nextIndexSum_cons_zero, ← e]
        simp only [wildcardCount, subsequenceCount_cons, prevIndexSum]
        have e₁ : i - 1 + 1 = i := by omega
        have h₁ := congrArg (· * subsequenceCount (b :: v) w) e₁
        have h₂ := congrArg (· * subsequenceCount v w) e₁
        simp only [Nat.add_mul, Nat.one_mul] at h₁ h₂
        by_cases h : b = a
        · simp only [ite_eq_left h, Nat.mul_add]
          omega
        · simp only [ite_eq_right h, Nat.add_zero]
          omega
      | succ j =>
        have h' : j ≤ v.length := Nat.le_of_succ_le_succ hj
        have e := ih (j + 1) (b :: v) (i + 1) hj (by omega)
        have e' := ih j v (i + 1) h' (by omega)
        rw [nextIndexSum_cons_succ, prevIndexSum_cons_succ, ← e, ← e']
        simp only [wildcardCount, subsequenceCount_cons]
        by_cases h : b = a
        · simp only [h, ↓reduceIte]; ac_rfl
        · simp only [h, ↓reduceIte, add_zero]


private def markIndex : ℕ → List A → List (A × Bool)
  | _, [] => []
  | 0, a :: v => (a, true) :: v.map (fun t => (t, false))
  | j + 1, a :: v => (a, false) :: markIndex j v

omit [DecidableEq A] in
private theorem markIndex_length (j : ℕ) (v : List A) : (markIndex j v).length = v.length := by
  induction v generalizing j with
  | nil => simp [markIndex]
  | cons a v ih => cases j <;> simp [markIndex, ih]

private def markedWeight {m : ℕ} (offset : ℕ) (p : A × Bool) (a : A × Fin m) : ZMod m :=
  if p.1 = a.1 then if p.2 then (a.2.val : ZMod m) + (offset : ZMod m) else 1 else 0

private theorem ordinaryWeight {m : ℕ} (hm : 0 < m) (offset i : ℕ) (v w : List A) :
    subsequenceWeight (markedWeight (m := m) offset) (v.map fun t => (t, false)) (readPhase hm w i) =
      (subsequenceCount v w : ZMod m) := by
  induction w generalizing v i with
  | nil => cases v <;> simp [readPhase, subsequenceCount]
  | cons a w ih =>
    cases v with
    | nil => simp [subsequenceCount]
    | cons b v =>
      simp only [List.map_cons, readPhase, List.zipIdx_cons, subsequenceWeight_cons,
        markedWeight, Bool.false_eq_true, ↓reduceIte, subsequenceCount_cons, Nat.cast_add]
      change subsequenceWeight (markedWeight offset) ((b :: v).map fun t => (t, false))
          (readPhase hm w (i + 1)) +
        (if b = a then 1 else 0) * subsequenceWeight (markedWeight offset)
          (v.map fun t => (t, false)) (readPhase hm w (i + 1)) = _
      rw [ih, ih]
      by_cases h : b = a <;> simp [h]

private theorem nextIndexSum_weight {m : ℕ} (hm : 0 < m) (offset j i : ℕ)
    (v w : List A) (hj : j < v.length) :
    (nextIndexSum j v w (i + offset) : ZMod m) =
      subsequenceWeight (markedWeight offset) (markIndex j v) (readPhase hm w i) := by
  induction w generalizing v j i with
  | nil =>
    cases v with
    | nil => simp at hj
    | cons a v => cases j <;> simp [nextIndexSum, markIndex, readPhase]
  | cons a w ih =>
    cases v with
    | nil => simp at hj
    | cons b v =>
      cases j with
      | zero =>
        simp only [nextIndexSum_cons_zero, Nat.cast_add, markIndex, readPhase, List.zipIdx_cons,
          List.map_cons, subsequenceWeight_cons]
        change _ = subsequenceWeight (markedWeight offset) (markIndex 0 (b :: v))
          (readPhase hm w (i + 1)) + markedWeight offset (b, true) (a, ⟨i % m, Nat.mod_lt _ hm⟩) *
            subsequenceWeight (markedWeight offset) (v.map fun t => (t, false)) (readPhase hm w (i + 1))
        rw [← ih 0 (i + 1) (b :: v) hj, ordinaryWeight hm]
        simp only [markedWeight, ZMod.natCast_mod, show i + offset + 1 = i + 1 + offset by omega]
        by_cases h : b = a <;> simp [h]
      | succ j =>
        have hj' : j < v.length := Nat.lt_of_succ_lt_succ hj
        simp only [nextIndexSum_cons_succ, Nat.cast_add, markIndex, readPhase, List.zipIdx_cons,
          List.map_cons, subsequenceWeight_cons]
        change _ = subsequenceWeight (markedWeight offset)
            (markIndex (j + 1) (b :: v)) (readPhase hm w (i + 1)) +
          markedWeight offset (b, false) (a, ⟨i % m, Nat.mod_lt _ hm⟩) *
            subsequenceWeight (markedWeight offset) (markIndex j v) (readPhase hm w (i + 1))
        rw [← ih (j + 1) (i + 1) (b :: v) hj, ← ih j (i + 1) v hj']
        simp only [markedWeight, show i + offset + 1 = i + 1 + offset by omega]
        by_cases h : b = a <;> simp [h]

universe u

theorem fibersAtMost_nextIndexSum {A α C : Type u} [DecidableEq A] [DecidableEq C] [Finite C]
    {L : C → Language α} (hL : IsLabelCode L) (hD : AtMost 1 (⨆ c, L c)∗)
    {m : ℕ} [NeZero m] (read : C → A) (v : List A) (j i : ℕ)
    (hj : j < v.length)
    (h : ∀ p : List (C × Fin m), p.length ≤ v.length →
      FibersAtMost 1 L (fun w => (subsequenceCount p (readPhase (Nat.pos_of_ne_zero (NeZero.ne m)) w) : ZMod m))) :
    FibersAtMost 1 L (fun w => (nextIndexSum j v (w.map read) i : ZMod m)) := by
  let hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  let f : C × Fin m → A × Fin m := fun p => (read p.1, p.2)
  have e (w : List C) : readPhase hm (w.map read) = (readPhase hm w).map f := by
    simp [readPhase, f, List.zipIdx_map, List.map_map, Function.comp_def]
  have eq : (fun w : List C => (nextIndexSum j v (w.map read) i : ZMod m)) =
      fun w => subsequenceWeight (fun p q => markedWeight i p (f q))
        (markIndex j v) (readPhase hm w) := by
    funext w
    have h := nextIndexSum_weight hm i j 0 v (w.map read) hj
    rw [Nat.zero_add, e, subsequenceWeight_map_word] at h
    exact h
  rw [eq]
  exact fibersAtMost_subsequenceWeight_read hL hD (fun w => readPhase hm w) h _ _ (by
    rw [markIndex_length])

private theorem firstIndexCount_eq_next (b : A) (v w : List A) (i : ℕ) :
    firstIndexCount (b :: v) w i = nextIndexSum 0 (b :: v) w i := by
  induction w generalizing i with
  | nil => simp [nextIndexSum, firstIndexCount, firstIndexCountBy]
  | cons a w ih => rw [firstIndexCount_cons, nextIndexSum_cons_zero, ih]

theorem fibersAtMost_firstIndexCount {A α C : Type u} [DecidableEq A] [DecidableEq C] [Finite C]
    {L : C → Language α} (hL : IsLabelCode L) (hD : AtMost 1 (⨆ c, L c)∗)
    {m : ℕ} [NeZero m] (read : C → A) (b : A) (v : List A)
    (h : ∀ p : List (C × Fin m), p.length ≤ v.length + 1 →
      FibersAtMost 1 L (fun w => (subsequenceCount p (readPhase (Nat.pos_of_ne_zero (NeZero.ne m)) w) : ZMod m))) :
    FibersAtMost 1 L (fun w => (firstIndexCount (b :: v) (w.map read) 0 : ZMod m)) := by
  simp_rw [firstIndexCount_eq_next]
  exact fibersAtMost_nextIndexSum hL hD read (b :: v) 0 0 (by simp) h

theorem fibersAtMost_wildcardCount {A α : Type u} [DecidableEq A] [Finite A]
    {L : A → Language α} (hL : IsLabelCode L) (h0 : ∀ a, AtMost 0 (L a))
    {m : ℕ} [NeZero m] (v : List A) (j : ℕ) (hj : j ≤ v.length)
    (hc : FibersAtMost 1 L (fun w => (subsequenceCount v w : ZMod m)))
    (h : ∀ p : List (A × Fin m), p.length ≤ v.length →
      FibersAtMost 1 L (fun w => (subsequenceCount p (readPhase (Nat.pos_of_ne_zero (NeZero.ne m)) w) : ZMod m))) :
    FibersAtMost 1 L (fun w => (wildcardCount v j w : ZMod m)) := by
  let hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hD := atMost_labeledDomain h0
  have hNext (k : ℕ) (hk : k ≤ v.length) :
      FibersAtMost 1 L (fun w => (nextIndexSum k v w 1 : ZMod m)) := by
    by_cases hlt : k < v.length
    · simpa using fibersAtMost_nextIndexSum hL hD id v k 1 hlt h
    · have he : k = v.length := by omega
      subst k
      simp only [nextIndexSum_right, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hlen (b : ZMod m) : AtMost 1 (labeledFiber L (fun w => (w.length : ZMod m)) b) := by
        rw [labeledFiber_zmod_val]
        exact atMost_labeledFiber_length_mod h0 hm _
      have h' : FibersAtMost 1 L (fun w => ((1 + (w.length : ZMod m)) *
          (subsequenceCount v w : ZMod m))) := by
        intro r
        exact AtMost.labeledFiber_finite_map hL (ι := Bool)
          (f := fun i w => if i then (w.length : ZMod m) else (subsequenceCount v w : ZMod m))
          hD (fun i => Bool.rec hc hlen i) (fun x => (1 + x true) * x false) r
      exact h'
  have hPrev : FibersAtMost 1 L (fun w => (prevIndexSum j v w 1 : ZMod m)) := by
    cases j with
    | zero =>
      simp only [prevIndexSum, Nat.sub_self, Nat.zero_mul, Nat.cast_zero]
      exact atMost_labeledFiber_const hD 0
    | succ j => exact hNext j (by omega)
  have eq : (fun w => (wildcardCount v j w : ZMod m)) =
      fun w => (nextIndexSum j v w 1 : ZMod m) - (prevIndexSum j v w 1 : ZMod m) -
        (subsequenceCount v w : ZMod m) := by
    funext w
    have e := congrArg (fun n : ℕ => (n : ZMod m)) (wildcardCount_gap j v w 1 hj Nat.one_pos)
    push_cast at e
    linear_combination e
  rw [eq]
  exact ((hNext j hj).sub hL hD hPrev).sub hL hD hc

end StarHeight
