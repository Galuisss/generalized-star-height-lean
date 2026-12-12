module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Tactic

@[expose] public section

namespace StarHeight

variable {A B C R : Type*}

/-- The sum over increasing choices of positions of the ordered products of their weights. -/
def subsequenceWeight [Semiring R] (weight : B → A → R) :
    List B → List A → R
  | [], _ => 1
  | _ :: _, [] => 0
  | b :: bs, a :: as =>
      subsequenceWeight weight (b :: bs) as + weight b a * subsequenceWeight weight bs as

@[simp] theorem subsequenceWeight_nil_pattern [Semiring R] (weight : B → A → R) (w : List A) :
    subsequenceWeight weight [] w = 1 := by
  cases w <;> rfl

@[simp] theorem subsequenceWeight_cons_nil [Semiring R] (weight : B → A → R) (b : B) (v : List B) :
    subsequenceWeight weight (b :: v) [] = 0 :=
  rfl

theorem subsequenceWeight_cons [Semiring R] (weight : B → A → R)
    (b : B) (v : List B) (a : A) (w : List A) :
    subsequenceWeight weight (b :: v) (a :: w) =
      subsequenceWeight weight (b :: v) w + weight b a * subsequenceWeight weight v w :=
  rfl

theorem subsequenceWeight_map_word [Semiring R] (weight : B → C → R) (f : A → C)
    (v : List B) (w : List A) :
    subsequenceWeight weight v (w.map f) = subsequenceWeight (fun b a => weight b (f a)) v w := by
  induction w generalizing v with
  | nil => cases v <;> rfl
  | cons a w ih =>
    cases v with
    | nil => simp
    | cons b v => simp only [List.map_cons, subsequenceWeight_cons, ih]

theorem subsequenceWeight_map_pattern [Semiring R] (weight : C → A → R) (f : B → C)
    (v : List B) (w : List A) :
    subsequenceWeight weight (v.map f) w = subsequenceWeight (fun b a => weight (f b) a) v w := by
  induction w generalizing v with
  | nil => cases v <;> rfl
  | cons a w ih =>
    cases v with
    | nil => simp
    | cons b v =>
      rw [List.map_cons, subsequenceWeight_cons, subsequenceWeight_cons, ih v]
      exact congrArg (fun r => r + weight (f b) a *
        subsequenceWeight (fun b a => weight (f b) a) v w) (ih (b :: v))

/-- Count the increasing choices of positions at which the corresponding tests hold. -/
def subsequenceCountBy (test : B → A → Bool) (pattern : List B) (word : List A) : ℕ :=
  subsequenceWeight (fun b a => if test b a then 1 else 0) pattern word

/-- Count all strictly increasing placements of the pattern in the word. -/
def subsequenceCount [DecidableEq A] (pattern word : List A) : ℕ :=
  subsequenceCountBy (fun b a => decide (b = a)) pattern word

/-- Each pattern entry has the form `(label, modulus, residue)`. The first letter of
the input has index `start`. -/
def positionSubsequenceCountFrom [DecidableEq A]
    (pattern : List (A × ℕ × ℕ)) (word : List A) (start : ℕ) : ℕ :=
  subsequenceCountBy
    (fun p a => decide (p.1 = a.1 ∧ a.2 % p.2.1 = p.2.2 % p.2.1)) pattern (word.zipIdx start)

/-- Count the placements of a pattern with position tests, indexing the input from zero. -/
def positionSubsequenceCount [DecidableEq A]
    (pattern : List (A × ℕ × ℕ)) (word : List A) : ℕ :=
  positionSubsequenceCountFrom pattern word 0

@[simp] theorem subsequenceCountBy_nil_pattern (test : B → A → Bool) (w : List A) :
    subsequenceCountBy test [] w = 1 :=
  subsequenceWeight_nil_pattern _ _

@[simp] theorem subsequenceCountBy_cons_nil (test : B → A → Bool) (b : B) (v : List B) :
    subsequenceCountBy test (b :: v) [] = 0 :=
  rfl

theorem subsequenceCountBy_cons (test : B → A → Bool) (b : B) (v : List B)
    (a : A) (w : List A) :
    subsequenceCountBy test (b :: v) (a :: w) =
      subsequenceCountBy test (b :: v) w +
        if test b a then subsequenceCountBy test v w else 0 := by
  unfold subsequenceCountBy
  rw [subsequenceWeight_cons]
  split <;> simp_all

theorem subsequenceCountBy_congr (f g : B → A → Bool) (v : List B) (w : List A)
    (h : ∀ b ∈ v, ∀ a ∈ w, f b a = g b a) :
    subsequenceCountBy f v w = subsequenceCountBy g v w := by
  induction w generalizing v with
  | nil => cases v <;> rfl
  | cons a w ih =>
    cases v with
    | nil => rfl
    | cons b v =>
      simp only [subsequenceCountBy_cons, h b (by simp) a (by simp)]
      rw [ih, ih]
      · exact fun b hb a ha => h b (List.mem_cons_of_mem _ hb) a (List.mem_cons_of_mem _ ha)
      · exact fun b hb a ha => h b hb a (List.mem_cons_of_mem _ ha)

theorem positionSubsequenceCountFrom_eq_of_dvd [DecidableEq A]
    (v : List (A × ℕ × ℕ)) (w : List A) (i d : ℕ)
    (h : ∀ p ∈ v, p.2.1 ∣ d) :
    positionSubsequenceCountFrom v w (i + d) = positionSubsequenceCountFrom v w i := by
  induction w generalizing v i with
  | nil => cases v <;> rfl
  | cons a w ih =>
    cases v with
    | nil => rfl
    | cons b v =>
      have hbd : b.2.1 ∣ d := h b (by simp)
      have hv : ∀ p ∈ v, p.2.1 ∣ d := fun p hp => h p (List.mem_cons_of_mem _ hp)
      have hmod : (i + d) % b.2.1 = i % b.2.1 := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hbd, add_zero, Nat.mod_mod]
      simp only [positionSubsequenceCountFrom, List.zipIdx_cons, subsequenceCountBy_cons,
        hmod, show i + d + 1 = i + 1 + d by omega]
      change positionSubsequenceCountFrom (b :: v) w (i + 1 + d) +
        (if decide (b.1 = a ∧ i % b.2.1 = b.2.2 % b.2.1)
          then positionSubsequenceCountFrom v w (i + 1 + d) else 0) =
        positionSubsequenceCountFrom (b :: v) w (i + 1) +
        (if decide (b.1 = a ∧ i % b.2.1 = b.2.2 % b.2.1)
          then positionSubsequenceCountFrom v w (i + 1) else 0)
      rw [ih _ _ h, ih _ _ hv]

/-- Read each label with its cyclic position, starting at the supplied index. -/
def readPhase {m : ℕ} (hm : 0 < m) (w : List A) (i : ℕ := 0) : List (A × Fin m) :=
  (w.zipIdx i).map (fun x => (x.1, ⟨x.2 % m, Nat.mod_lt _ hm⟩))

theorem subsequenceCount_indexedFin [DecidableEq A] {d : ℕ} (hd : 0 < d)
    (v : List (A × Fin d)) (w : List A) (i : ℕ) :
    subsequenceCount v ((w.zipIdx i).map (fun a => (a.1, ⟨a.2 % d, Nat.mod_lt _ hd⟩))) =
      positionSubsequenceCountFrom (v.map (fun p => (p.1, d, p.2.val))) w i := by
  unfold subsequenceCount positionSubsequenceCountFrom subsequenceCountBy
  rw [subsequenceWeight_map_word, subsequenceWeight_map_pattern]
  congr 1
  funext p a
  obtain ⟨b, j⟩ := p
  simp only [Prod.mk.injEq, Fin.ext_iff, Nat.mod_eq_of_lt j.isLt]
  simp only [eq_comm (a := a.2 % d) (b := j.val)]

end StarHeight

namespace StarHeight

variable {A B R : Type*}

/-- All cuts of a word into a prefix and a suffix, including both end cuts. -/
def prefixSuffixCuts : List B → List (List B × List B)
  | [] => [([], [])]
  | b :: v => ([], b :: v) :: (prefixSuffixCuts v).map (fun c => (b :: c.1, c.2))

@[simp] theorem prefixSuffixCuts_nil : prefixSuffixCuts ([] : List B) = [([], [])] :=
  rfl

theorem prefixSuffixCuts_cons (b : B) (v : List B) :
    prefixSuffixCuts (b :: v) =
      ([], b :: v) :: (prefixSuffixCuts v).map (fun c => (b :: c.1, c.2)) :=
  rfl

theorem mem_prefixSuffixCuts (c : List B × List B) (v : List B) :
    c ∈ prefixSuffixCuts v ↔ c.1 ++ c.2 = v := by
  obtain ⟨p, q⟩ := c
  induction v generalizing p q with
  | nil => cases p <;> cases q <;> simp [prefixSuffixCuts]
  | cons b v ih =>
    cases p with
    | nil => simp [prefixSuffixCuts]
    | cons a p =>
      constructor
      · simp only [prefixSuffixCuts_cons, List.mem_cons, Prod.mk.injEq, List.cons_ne_nil,
          false_and, false_or, List.mem_map, List.cons_append, List.cons.injEq]
        rintro ⟨⟨left, right⟩, hc, h, hr⟩
        obtain ⟨h, rfl⟩ := h
        obtain rfl : right = q := hr
        exact ⟨h.symm, (ih _ _).mp hc⟩
      · rw [List.cons_append, List.cons.injEq]
        rintro ⟨rfl, hpq⟩
        exact List.mem_cons_of_mem _ <|
          List.mem_map.mpr ⟨(p, q), (ih p q).mpr hpq, rfl⟩

private theorem sum_left_distrib [Semiring R] (a : R) (l : List R) :
    a * l.sum = (l.map (a * ·)).sum := by
  induction l with
  | nil => exact mul_zero a
  | cons b l ih => simp [mul_add, ih]

/-- A placement in concatenated input splits the pattern at the cut between the inputs. -/
theorem subsequenceWeight_append [Semiring R] (weight : B → A → R)
    (v : List B) (x y : List A) :
    subsequenceWeight weight v (x ++ y) =
      ((prefixSuffixCuts v).map
        (fun c => subsequenceWeight weight c.1 x * subsequenceWeight weight c.2 y)).sum := by
  induction x generalizing v with
  | nil =>
    cases v with
    | nil => simp
    | cons b v =>
      simp only [List.nil_append, prefixSuffixCuts_cons, List.map_cons, List.sum_cons,
        subsequenceWeight_nil_pattern, one_mul, List.map_map]
      have hz : ((prefixSuffixCuts v).map (fun c => (0 : R))).sum = 0 := by simp
      change subsequenceWeight weight (b :: v) y =
        subsequenceWeight weight (b :: v) y +
          ((prefixSuffixCuts v).map (fun c =>
            subsequenceWeight weight (b :: c.1) [] * subsequenceWeight weight c.2 y)).sum
      simp only [subsequenceWeight_cons_nil, zero_mul, hz, add_zero]
  | cons a x ih =>
    cases v with
    | nil => simp
    | cons b v =>
      rw [List.cons_append, subsequenceWeight_cons, ih (b :: v), ih v]
      simp only [prefixSuffixCuts_cons, List.map_cons, List.map_map, List.sum_cons,
        subsequenceWeight_nil_pattern, one_mul]
      rw [sum_left_distrib, List.map_map, add_assoc, ← List.sum_map_add]
      congr 2
      apply List.map_congr_left
      intro c _
      change subsequenceWeight weight (b :: c.1) x * subsequenceWeight weight c.2 y +
        weight b a * (subsequenceWeight weight c.1 x * subsequenceWeight weight c.2 y) =
        subsequenceWeight weight (b :: c.1) (a :: x) * subsequenceWeight weight c.2 y
      rw [subsequenceWeight_cons, add_mul, mul_assoc]

theorem subsequenceWeight_eq_zero_of_length_lt [Semiring R] (weight : B → A → R)
    (v : List B) (w : List A) (h : w.length < v.length) :
    subsequenceWeight weight v w = 0 := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => simp at h
    | cons => rfl
  | cons a w ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      rw [subsequenceWeight_cons, ih (b :: v) (by simpa using (Nat.lt_of_succ_lt h)),
        ih v (by simpa using h)]
      simp

theorem subsequenceWeight_of_length_eq [Semiring R] (weight : B → A → R)
    (v : List B) (w : List A) (h : v.length = w.length) :
    subsequenceWeight weight v w = (List.zipWith weight v w).prod := by
  induction w generalizing v with
  | nil =>
    have : v = [] := List.length_eq_zero_iff.mp h
    subst v
    rfl
  | cons a w ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      have he : v.length = w.length := Nat.succ.inj h
      simp only [subsequenceWeight_cons, List.zipWith_cons_cons, List.prod_cons,
        subsequenceWeight_eq_zero_of_length_lt weight (b :: v) w (by simp [he]),
        zero_add, ih _ he]

end StarHeight

namespace StarHeight

variable {A B R : Type*}

/-- The orderings of two patterns, allowing one position from each pattern to coincide.
Each ordering contributes separately. -/
def overlappingShuffles (merge : B → B → B) : List B → List B → List (List B)
  | [], v => [v]
  | u, [] => [u]
  | a :: u, b :: v =>
    ((overlappingShuffles merge u (b :: v)).map (a :: ·) ++
      (overlappingShuffles merge (a :: u) v).map (b :: ·)) ++
      (overlappingShuffles merge u v).map (merge a b :: ·)
termination_by u v => u.length + v.length

@[simp] theorem overlappingShuffles_nil_left (merge : B → B → B) (v : List B) :
    overlappingShuffles merge [] v = [v] := by
  rw [overlappingShuffles]

@[simp] theorem overlappingShuffles_nil_right (merge : B → B → B) (u : List B) :
    overlappingShuffles merge u [] = [u] := by
  cases u <;> simp [overlappingShuffles]

theorem overlappingShuffles_cons_cons (merge : B → B → B) (a b : B) (u v : List B) :
    overlappingShuffles merge (a :: u) (b :: v) =
      ((overlappingShuffles merge u (b :: v)).map (a :: ·) ++
        (overlappingShuffles merge (a :: u) v).map (b :: ·)) ++
        (overlappingShuffles merge u v).map (merge a b :: ·) := by
  rw [overlappingShuffles]

private theorem sum_prepend_weights [Semiring R] (weight : B → A → R)
    (b : B) (x : A) (w : List A) (vs : List (List B)) :
    ((vs.map (b :: ·)).map (fun v => subsequenceWeight weight v (x :: w))).sum =
      ((vs.map (b :: ·)).map (fun v => subsequenceWeight weight v w)).sum +
        weight b x * (vs.map (fun v => subsequenceWeight weight v w)).sum := by
  simp only [List.map_map, sum_left_distrib]
  rw [← List.sum_map_add]
  rfl

/-- Multiplying counts enumerates the shuffles of the selected positions and their coincidences. -/
theorem subsequenceWeight_mul [CommSemiring R] (weight : B → A → R)
    (merge : B → B → B) (hm : ∀ b c a, weight (merge b c) a = weight b a * weight c a)
    (u v : List B) (w : List A) :
    subsequenceWeight weight u w * subsequenceWeight weight v w =
      ((overlappingShuffles merge u v).map (fun p => subsequenceWeight weight p w)).sum := by
  induction w generalizing u v with
  | nil =>
    cases u with
    | nil => simp
    | cons a u =>
      cases v with
      | nil => simp
      | cons b v =>
        simp only [subsequenceWeight_cons_nil, mul_zero, overlappingShuffles_cons_cons,
          List.map_append, List.sum_append, List.map_map]
        have ez (t : B) (ps : List (List B)) :
            (ps.map (fun p => subsequenceWeight weight (t :: p) [])).sum = 0 := by simp
        rw [show ((fun p => subsequenceWeight weight p []) ∘ (a :: ·)) =
          fun p => subsequenceWeight weight (a :: p) [] from rfl,
          show ((fun p => subsequenceWeight weight p []) ∘ (b :: ·)) =
            fun p => subsequenceWeight weight (b :: p) [] from rfl,
          show ((fun p => subsequenceWeight weight p []) ∘ (merge a b :: ·)) =
            fun p => subsequenceWeight weight (merge a b :: p) [] from rfl,
          ez, ez, ez, add_zero, add_zero]
  | cons x w ih =>
    cases u with
    | nil => simp
    | cons a u =>
      cases v with
      | nil => simp
      | cons b v =>
        have eq := ih (a :: u) (b :: v)
        rw [overlappingShuffles_cons_cons] at eq
        simp only [List.map_append, List.sum_append] at eq
        rw [subsequenceWeight_cons, subsequenceWeight_cons, overlappingShuffles_cons_cons]
        simp only [List.map_append, List.sum_append, sum_prepend_weights, hm]
        rw [← ih u (b :: v), ← ih (a :: u) v, ← ih u v]
        calc
          _ = subsequenceWeight weight (a :: u) w * subsequenceWeight weight (b :: v) w +
              (weight a x * (subsequenceWeight weight u w * subsequenceWeight weight (b :: v) w) +
               weight b x * (subsequenceWeight weight (a :: u) w * subsequenceWeight weight v w) +
               weight a x * weight b x * (subsequenceWeight weight u w * subsequenceWeight weight v w)) := by
            ring
          _ = _ := by rw [eq]; ring

end StarHeight
