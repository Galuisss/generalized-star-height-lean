module

public import StarHeight.CountsBase
public import Mathlib.Data.List.OfFn

/-! Expansion of placements according to the blocks they meet. -/

@[expose] public section

open List

namespace StarHeight

variable {A B C R : Type*}

/-- The decompositions of the pattern into consecutive nonempty pieces. -/
def patternPartitions : List B → List (List (List B))
  | [] => [[]]
  | b :: v => (prefixSuffixCuts v).attach.flatMap fun c =>
      (patternPartitions c.val.2).map ((b :: c.val.1) :: ·)
termination_by v => v.length
decreasing_by
  have e := congrArg List.length ((mem_prefixSuffixCuts c.val v).mp c.property)
  simp only [List.length_append, List.length_cons] at *
  omega

@[simp] theorem patternPartitions_nil : patternPartitions ([] : List B) = [[]] := by
  rw [patternPartitions]

theorem patternPartitions_cons (b : B) (v : List B) :
    patternPartitions (b :: v) = (prefixSuffixCuts v).attach.flatMap (fun c =>
      (patternPartitions c.val.2).map ((b :: c.val.1) :: ·)) := by
  rw [patternPartitions]

theorem patternPartitions_nonempty_pieces (v : List B) {p : List (List B)}
    (hp : p ∈ patternPartitions v) : ∀ x ∈ p, x ≠ [] := by
  cases hv : v with
  | nil =>
    obtain rfl : p = [] := by simpa [hv] using hp
    simp
  | cons b v =>
    rw [hv, patternPartitions_cons] at hp
    obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · exact patternPartitions_nonempty_pieces c.val.2 hq x hx
termination_by v.length
decreasing_by
  have e := congrArg List.length ((mem_prefixSuffixCuts c.val v).mp c.property)
  simp only [hv, List.length_append, List.length_cons] at *
  omega

theorem patternPartitions_flatten (v : List B) {p : List (List B)}
    (hp : p ∈ patternPartitions v) : p.flatten = v := by
  cases hv : v with
  | nil =>
    obtain rfl : p = [] := by simpa [hv] using hp
    rfl
  | cons b v =>
    rw [hv, patternPartitions_cons] at hp
    obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
    simp only [List.flatten_cons, patternPartitions_flatten c.val.2 hq, List.cons_append,
      (mem_prefixSuffixCuts c.val v).mp c.property]
termination_by v.length
decreasing_by
  have e := congrArg List.length ((mem_prefixSuffixCuts c.val v).mp c.property)
  simp only [hv, List.length_append, List.length_cons] at *
  omega

private theorem sum_mul_left [Semiring R] (a : R) (l : List R) :
    a * l.sum = (l.map (a * ·)).sum := by
  induction l with
  | nil => exact mul_zero a
  | cons b l ih => simp [mul_add, ih]

private theorem sum_map_flatMap [AddMonoid R] (l : List B) (f : B → List C) (g : C → R) :
    ((l.flatMap f).map g).sum = (l.map fun b => ((f b).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [ih]

private theorem sum_patternPartitions_cons [Semiring R] (weight : List B → C → R)
    (v : B) (p : List B) (x : C) (xs : List C) :
    ((patternPartitions (v :: p)).map (fun r => subsequenceWeight weight r (x :: xs))).sum =
      ((patternPartitions (v :: p)).map (fun r => subsequenceWeight weight r xs)).sum +
        ((prefixSuffixCuts p).map
          (fun c => weight (v :: c.1) x *
            ((patternPartitions c.2).map (fun r => subsequenceWeight weight r xs)).sum)).sum := by
  rw [patternPartitions_cons]
  simp only [sum_map_flatMap, List.map_map]
  have he (f : List B × List B → R) :
      (((prefixSuffixCuts p).attach.map (f ∘ Subtype.val))).sum =
        ((prefixSuffixCuts p).map f).sum := by
    exact congrArg List.sum (List.attach_map_val (f := f))
  rw [← he, ← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply]
  rw [sum_mul_left, List.map_map, ← List.sum_map_add]
  rfl

/-- Grouping the occupied blocks replaces the original pattern by consecutive nonempty pieces. -/
theorem subsequenceWeight_flatMap [Semiring R] (weight : B → A → R)
    (expand : C → List A) (v : List B) (blocks : List C) :
    subsequenceWeight weight v (blocks.flatMap expand) =
      ((patternPartitions v).map (fun p =>
        subsequenceWeight (fun u b => subsequenceWeight weight u (expand b)) p blocks)).sum := by
  induction blocks generalizing v with
  | nil =>
    cases v with
    | nil => simp
    | cons b v =>
      simp [patternPartitions_cons, sum_map_flatMap, List.map_map, Function.comp_def]
  | cons x xs ih =>
    cases v with
    | nil => simp
    | cons b v =>
      rw [sum_patternPartitions_cons, ← ih, List.flatMap_cons, subsequenceWeight_append,
        prefixSuffixCuts_cons]
      simp only [List.map_cons, List.sum_cons, subsequenceWeight_nil_pattern, one_mul, List.map_map]
      simp_rw [← ih]
      rfl

private theorem partition_length (p : List (List B)) (h : ∀ x ∈ p, x ≠ []) :
    p.length ≤ p.flatten.length := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have ha := List.length_pos_of_ne_nil (h a (by simp))
    have hh := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

theorem patternPartitions_length_le (v : List B) {p : List (List B)}
    (hp : p ∈ patternPartitions v) : p.length ≤ v.length := by
  rw [← patternPartitions_flatten v hp]
  exact partition_length p (patternPartitions_nonempty_pieces v hp)


open scoped BigOperators Computability

private theorem sum_pi_cons {n : ℕ} [Fintype A] [AddCommMonoid R]
    (f : (Fin (n + 1) → A) → R) :
    (∑ p, f p) = ∑ a : A, ∑ p : Fin n → A, f (Fin.cons a p) := by
  rw [← (Fin.consEquiv (fun _ => A)).sum_comp f, Fintype.sum_prod_type]
  rfl

theorem subsequenceCount_cons [DecidableEq A] (a : A) (v : List A) (b : A) (w : List A) :
    subsequenceCount (a :: v) (b :: w) =
      subsequenceCount (a :: v) w + if a = b then subsequenceCount v w else 0 := by
  simp only [subsequenceCount, subsequenceCountBy_cons, decide_eq_true_eq]

/-- Expanding the weight of each selected label gives ordinary subsequence counts
of patterns of the same length. -/
theorem subsequenceWeight_eq_sum_counts [Fintype A] [DecidableEq A] [CommSemiring R]
    (weight : B → A → R) (v : List B) (w : List A) :
    subsequenceWeight weight v w = ∑ p : Fin v.length → A,
      (List.zipWith weight v (List.ofFn p)).prod * (subsequenceCount (List.ofFn p) w : R) := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => simp [subsequenceCount]
    | cons b v =>
      simp only [List.length_cons, sum_pi_cons, List.ofFn_cons, List.zipWith_cons_cons,
        List.prod_cons, subsequenceWeight_cons_nil, subsequenceCount, subsequenceCountBy_cons_nil,
        Nat.cast_zero, mul_zero, Finset.sum_const_zero]
  | cons x w ih =>
    cases v with
    | nil => simp [subsequenceCount]
    | cons b v =>
      rw [subsequenceWeight_cons, ih (b :: v), ih v]
      simp only [List.length_cons, sum_pi_cons, List.ofFn_cons, List.zipWith_cons_cons,
        List.prod_cons, subsequenceCount_cons, Nat.cast_add, mul_add, Finset.sum_add_distrib]
      congr 1
      have he (a : A) (p : Fin v.length → A) :
          (weight b a * (List.zipWith weight v (List.ofFn p)).prod) *
            (↑(if a = x then subsequenceCount (List.ofFn p) w else 0) : R) =
            if a = x then weight b a * ((List.zipWith weight v (List.ofFn p)).prod *
              (subsequenceCount (List.ofFn p) w : R)) else 0 := by
        split <;> simp [mul_assoc]
      simp_rw [he]
      have hsum (a : A) : (∑ p : Fin v.length → A,
          if a = x then weight b a * ((List.zipWith weight v (List.ofFn p)).prod *
            (subsequenceCount (List.ofFn p) w : R)) else 0) =
          if a = x then weight b a * ∑ p : Fin v.length → A,
            (List.zipWith weight v (List.ofFn p)).prod * (subsequenceCount (List.ofFn p) w : R)
          else 0 := by
        by_cases h : a = x <;> simp [h, Finset.mul_sum]
      simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

universe u

theorem fibersAtMost_subsequenceWeight {A α : Type u} [Finite A] [DecidableEq A]
    {L : A → Language α} (hL : IsLabelCode L) (hD : AtMost 1 (⨆ a, L a)∗)
    {m : ℕ} [NeZero m] {n : ℕ}
    (h : ∀ v : List A, v.length ≤ n →
      FibersAtMost 1 L (fun w => (subsequenceCount v w : ZMod m)))
    (weight : B → A → ZMod m) (v : List B) (hv : v.length ≤ n) :
    FibersAtMost 1 L (subsequenceWeight weight v) := by
  classical
  let := Fintype.ofFinite A
  let f (p : Fin v.length → A) (w : List A) :=
    (List.zipWith weight v (List.ofFn p)).prod * (subsequenceCount (List.ofFn p) w : ZMod m)
  have e : subsequenceWeight weight v = (fun w => ∑ p : Fin v.length → A, f p w) :=
    funext (subsequenceWeight_eq_sum_counts weight v)
  rw [e]
  refine FibersAtMost.sum hL hD Finset.univ f (fun p _ => ?_)
  exact (h (List.ofFn p) (by simpa using hv)).map hL hD
    (fun x => (List.zipWith weight v (List.ofFn p)).prod * x)

/-- Fiber bounds for ordinary counts transfer through an arbitrary grouping when
all groups are themselves concatenations of the original labels. -/
theorem fibersAtMost_subsequenceWeight_flatMap {A α : Type u} [Finite A] [DecidableEq A]
    {L : A → Language α} (hL : IsLabelCode L) (hD : AtMost 1 (⨆ a, L a)∗)
    {m : ℕ} [NeZero m] {n : ℕ}
    (h : ∀ v : List A, v.length ≤ n →
      FibersAtMost 1 L (fun w => (subsequenceCount v w : ZMod m)))
    (weight : B → C → ZMod m) (expand : A → List C) (v : List B) (hv : v.length ≤ n) :
    FibersAtMost 1 L (fun w => subsequenceWeight weight v (w.flatMap expand)) := by
  classical
  let f (p : List (List B)) := subsequenceWeight
    (fun u a => subsequenceWeight weight u (expand a)) p
  have hp (p : List (List B)) (hp : p ∈ patternPartitions v) :
      FibersAtMost 1 L (f p) :=
    fibersAtMost_subsequenceWeight hL hD h _ _ ((patternPartitions_length_le _ hp).trans hv)
  let parts := (patternPartitions v).attach
  have e (w : List A) : subsequenceWeight weight v (w.flatMap expand) =
      (parts.map (fun p => f p.val w)).sum := by
    rw [show (parts.map (fun p => f p.val w)) = (patternPartitions v).map (fun p => f p w) from
      List.attach_map_val (l := patternPartitions v) (f := fun p => f p w)]
    exact subsequenceWeight_flatMap weight expand v w
  have hw (l : List {p // p ∈ patternPartitions v}) :
      FibersAtMost 1 L (fun w => (l.map (fun p => f p.val w)).sum) := by
    induction l with
    | nil => exact atMost_labeledFiber_const hD 0
    | cons p l ih =>
      intro r
      exact AtMost.labeledFiber_finite_map hL (ι := Bool)
        (f := fun i w => if i then f p.val w else (l.map (fun p => f p.val w)).sum) hD
        (fun i => Bool.rec ih (hp p.val p.property) i) (fun v => v true + v false) r
  exact (congrArg (FibersAtMost 1 L) (funext e)).mpr (hw parts)


theorem fibersAtMost_subsequenceWeight_read {A α : Type u} [Finite C] [DecidableEq C]
    {L : A → Language α} (hL : IsLabelCode L) (hD : AtMost 1 (⨆ a, L a)∗)
    {m : ℕ} [NeZero m] {n : ℕ} (read : List A → List C)
    (h : ∀ v : List C, v.length ≤ n →
      FibersAtMost 1 L (fun w => (subsequenceCount v (read w) : ZMod m)))
    (weight : B → C → ZMod m) (v : List B) (hv : v.length ≤ n) :
    FibersAtMost 1 L (fun w => subsequenceWeight weight v (read w)) := by
  classical
  let := Fintype.ofFinite C
  let f (p : Fin v.length → C) (w : List A) :=
    (List.zipWith weight v (List.ofFn p)).prod * (subsequenceCount (List.ofFn p) (read w) : ZMod m)
  have e : (fun w => subsequenceWeight weight v (read w)) =
      (fun w => ∑ p : Fin v.length → C, f p w) :=
    funext fun w => subsequenceWeight_eq_sum_counts weight v (read w)
  rw [e]
  refine FibersAtMost.sum hL hD Finset.univ f (fun p _ => ?_)
  exact (h (List.ofFn p) (by simpa using hv)).map hL hD
    (fun x => (List.zipWith weight v (List.ofFn p)).prod * x)

end StarHeight
