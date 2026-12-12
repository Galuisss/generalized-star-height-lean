module

public import StarHeight.CountsBlocks
public import StarHeight.CountsPeriod

/-! Group runs of a distinguished label and count choices preceding a selected label. -/

@[expose] public section

open scoped BigOperators Computability
open List

namespace StarHeight

variable {A B : Type*}

/-- A run of the selected label terminated by a different label. -/
abbrev LabelRun (z : A) := ℕ × {a : A // a ≠ z}

def runLabels (z : A) (r : LabelRun z) : List A :=
  List.replicate r.1 z ++ [r.2.val]

theorem exists_labelRuns (z : A) (w : List A) :
    ∃ runs : List (LabelRun z), ∃ n : ℕ, w = runs.flatMap (runLabels z) ++ List.replicate n z := by
  induction w with
  | nil => exact ⟨[], 0, rfl⟩
  | cons a w ih =>
    obtain ⟨rs, n, e⟩ := ih
    by_cases h : a = z
    · subst a
      cases rs with
      | nil => exact ⟨[], n + 1, congrArg (z :: ·) e⟩
      | cons p ps =>
        exact ⟨(p.1 + 1, p.2) :: ps, n, congrArg (z :: ·) e⟩
    · refine ⟨(0, ⟨a, h⟩) :: rs, n, ?_⟩
      simp only [List.flatMap_cons, runLabels, List.replicate_zero, List.nil_append,
        List.cons_append, List.cons.injEq, true_and]
      exact e

/-- Sum the index of the first selected letter over all placements of a pattern. -/
def firstIndexCountBy (test : B → A → Bool) : List B → List A → ℕ → ℕ
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | b :: v, a :: w, i =>
      firstIndexCountBy test (b :: v) w (i + 1) +
        if test b a then i * subsequenceCountBy test v w else 0

def firstIndexCount [DecidableEq A] : List A → List A → ℕ → ℕ :=
  firstIndexCountBy (fun b a => decide (b = a))

theorem firstIndexCount_cons [DecidableEq A] (b : A) (v : List A) (a : A) (w : List A) (i : ℕ) :
    firstIndexCount (b :: v) (a :: w) i =
      firstIndexCount (b :: v) w (i + 1) + if b = a then i * subsequenceCount v w else 0 := by
  simp only [firstIndexCount, firstIndexCountBy, decide_eq_true_eq, subsequenceCount]

private theorem count_skip_replicate [DecidableEq A] (z b : A) (v w : List A) (hz : b ≠ z)
    (n : ℕ) : subsequenceCount (b :: v) (List.replicate n z ++ w) =
      subsequenceCount (b :: v) w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, subsequenceCount_cons, ite_eq_right hz, add_zero, ih]

private theorem count_skip_initial_run [DecidableEq A] (z b : A) (v w : List A)
    (hz : b ≠ z) (n : ℕ) :
    subsequenceCount (z :: b :: v) (List.replicate n z ++ w) =
      subsequenceCount (z :: b :: v) w + n * subsequenceCount (b :: v) w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, subsequenceCount_cons, ite_eq_left rfl,
      ih, count_skip_replicate _ _ _ _ hz, Nat.succ_mul, add_assoc]

private theorem firstIndex_skip_replicate [DecidableEq A] (z b : A) (v w : List A) (hz : b ≠ z)
    (n i : ℕ) : firstIndexCount (b :: v) (List.replicate n z ++ w) i =
      firstIndexCount (b :: v) w (i + n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, firstIndexCount_cons, ite_eq_right hz, add_zero,
      ih, show i + 1 + n = i + (n + 1) by omega]

private theorem subsequenceCount_runs [DecidableEq A] (z : A) (v : List A)
    (hv : ∀ b ∈ v, b ≠ z) (runs : List (LabelRun z)) (n : ℕ) :
    subsequenceCount v (runs.flatMap (runLabels z) ++ List.replicate n z) =
      subsequenceCount v (runs.map fun r => r.2.val) := by
  induction runs generalizing v with
  | nil =>
    cases v with
    | nil => simp [subsequenceCount]
    | cons b v =>
      simpa using (count_skip_replicate z b v [] (hv b (by simp)) n)
  | cons p ps ih =>
    cases v with
    | nil => simp [subsequenceCount]
    | cons b v =>
      obtain ⟨k, a⟩ := p
      have hb := hv b (by simp)
      have hv' : ∀ a ∈ v, a ≠ z := fun a ha => hv a (List.mem_cons_of_mem _ ha)
      simp only [List.map_cons, List.flatMap_cons, runLabels, List.append_assoc,
        List.cons_append]
      rw [count_skip_replicate _ _ _ _ hb, subsequenceCount_cons, subsequenceCount_cons]
      simp only [List.nil_append, ih _ hv, ih _ hv']

/-- For a nonempty pattern avoiding the skipped label, the difference of the two
first-index sums counts its placements with an additional initial skipped label. -/
theorem firstIndexCount_runs [DecidableEq A] (z b : A) (v : List A)
    (hv : ∀ a ∈ b :: v, a ≠ z) (runs : List (LabelRun z)) (r i d : ℕ) :
    firstIndexCount (b :: v) (runs.flatMap (runLabels z) ++ List.replicate r z) (i + d) =
      firstIndexCount (b :: v) (runs.map fun r => r.2.val) i +
        subsequenceCount (z :: b :: v) (runs.flatMap (runLabels z) ++ List.replicate r z) +
        d * subsequenceCount (b :: v) (runs.map fun r => r.2.val) := by
  have hb := hv b (by simp)
  induction runs generalizing i d with
  | nil =>
    simp only [List.flatMap_nil, List.nil_append, List.map_nil]
    have e₁ := firstIndex_skip_replicate z b v [] hb r (i + d)
    have e₂ := count_skip_initial_run z b v [] hb r
    rw [List.append_nil] at e₁ e₂
    rw [e₁, e₂]
    simp [firstIndexCount, firstIndexCountBy, subsequenceCount]
  | cons p ps ih =>
    obtain ⟨k, a⟩ := p
    let tail := ps.flatMap (runLabels z) ++ List.replicate r z
    let ends := ps.map fun r => r.2.val
    simp only [List.map_cons, List.flatMap_cons, runLabels, List.append_assoc,
      List.cons_append]
    change firstIndexCount (b :: v) (List.replicate k z ++ a.val :: tail) (i + d) =
      firstIndexCount (b :: v) (a.val :: ends) i +
        subsequenceCount (z :: b :: v) (List.replicate k z ++ a.val :: tail) +
        d * subsequenceCount (b :: v) (a.val :: ends)
    have he : subsequenceCount v tail = subsequenceCount v ends :=
      subsequenceCount_runs z v (fun c hc => hv c (List.mem_cons_of_mem _ hc)) ps r
    have heb : subsequenceCount (b :: v) tail = subsequenceCount (b :: v) ends :=
      subsequenceCount_runs z (b :: v) hv ps r
    have hnae : z ≠ a.val := a.property.symm
    rw [firstIndex_skip_replicate _ _ _ _ hb, count_skip_initial_run _ _ _ _ hb,
      firstIndexCount_cons, firstIndexCount_cons, subsequenceCount_cons z,
      ite_eq_right hnae, add_zero, show i + d + k + 1 = (i + 1) + (d + k) by omega]
    rw [show firstIndexCount (b :: v) tail ((i + 1) + (d + k)) = _ from ih (i + 1) (d + k)]
    rw [subsequenceCount_cons b v a.val tail, subsequenceCount_cons b v a.val ends, he, heb]
    change _ = firstIndexCount (b :: v) ends (i + 1) + _ + _ + _
    by_cases h : b = a.val <;> simp only [h, ↓reduceIte] <;> ring

theorem firstIndexCountBy_map_word (test : B → A → Bool) {C : Type*} (f : C → A)
    (v : List B) (w : List C) (i : ℕ) :
    firstIndexCountBy test v (w.map f) i = firstIndexCountBy (fun b a => test b (f a)) v w i := by
  induction w generalizing v i with
  | nil => cases v <;> rfl
  | cons a w ih =>
    cases v with
    | nil => rfl
    | cons b v =>
      simp only [List.map_cons, firstIndexCountBy, ih]
      have e : subsequenceCountBy test v (w.map f) =
          subsequenceCountBy (fun b a => test b (f a)) v w :=
        subsequenceWeight_map_word _ _ _ _
      rw [e]

end StarHeight
