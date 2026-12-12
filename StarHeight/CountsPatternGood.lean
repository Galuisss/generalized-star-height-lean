module

public import StarHeight.CountsLeading
public import StarHeight.CountsInduction

/-! The length induction for counts on represented prefix codes. -/

@[expose] public section

open scoped Computability BigOperators
open List

namespace StarHeight

universe u
variable {A α : Type u}

private theorem wildcardCount_eq_sum [DecidableEq A] [Fintype A] (v₀ v₁ w : List A) :
    wildcardCount (v₀ ++ v₁) v₀.length w = ∑ a : A, subsequenceCount (v₀ ++ a :: v₁) w := by
  induction w generalizing v₀ v₁ with
  | nil =>
    cases v₀ <;> simp [wildcardCount, subsequenceCount]
  | cons x w ih =>
    cases v₀ with
    | nil =>
      simp only [List.nil_append, List.length_nil, wildcardCount, subsequenceCount_cons,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact congrArg (· + subsequenceCount v₁ w) (by simpa only [List.nil_append, List.length_nil] using ih [] v₁)
    | cons b v₀ =>
      simp only [List.cons_append, List.length_cons, wildcardCount, subsequenceCount_cons,
        Finset.sum_add_distrib]
      have hmain := ih (b :: v₀) v₁
      simp only [List.cons_append, List.length_cons] at hmain
      rw [hmain]
      by_cases he : b = x
      · simp only [he, ↓reduceIte]
        exact congrArg (fun t => (∑ a : A, subsequenceCount (x :: v₀ ++ a :: v₁) w) + t)
          (ih v₀ v₁)
      · simp [he]

private theorem fibersAtMost_starting_with_good [Finite A] [DecidableEq A]
    {L : A → Language α} {n m : ℕ} (hm : 0 < m) (hn : 2 ≤ n)
    (hL : IsLabelCode L) (h0 : ∀ a, AtMost 0 (L a))
    (hOrd : OrdinaryCountsBelow n m L) (hIdx : IndexedCountsBelow n m m hm L)
    (z : A) {R : ℕ} {G : CappedRun z R → Language α} (hG : IsLabelCode G)
    (hG0 : ∀ c, AtMost 0 (G c))
    (hRep : ∀ c w, w ∈ G c ↔ ∃ k, min k R = c.1.val ∧
      w ∈ wordLanguage L (runLabels z (k, c.2)))
    (hz : AtMost 0 (L z)∗) (hGIdx : IndexedCountsBelow n m m hm G)
    (v : List A) (hv : v.length + 1 = n) :
    FibersAtMost 1 L (fun w => (subsequenceCount (z :: v) w : ZMod m)) := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  let _ : Fintype A := Fintype.ofFinite A
  have hDL := atMost_labeledDomain h0
  have hDG := atMost_labeledDomain hG0
  by_cases hnone : ∀ a ∈ v, a ≠ z
  · cases v with
    | nil => simp at hv; omega
    | cons b v =>
      apply fibersAtMost_leading_of_runGrouping hL v hnone hz hRep
      · have hs := fibersAtMost_firstIndexCount hL hDL id b v
          (fun p hp => hIdx p (by simp only [List.length_cons] at hv; omega))
        simpa using hs
      · exact fibersAtMost_firstIndexCount hG hDG (fun c => c.2.val) b v
          (fun p hp => hGIdx p (by simp only [List.length_cons] at hv; omega))
  · push Not at hnone
    obtain ⟨a, ha, he⟩ := hnone
    have hzmem : z ∈ v := he ▸ ha
    obtain ⟨p, q, heq⟩ := List.append_of_mem hzmem
    rw [heq] at hv ⊢
    let f (a : A) (w : List A) := (subsequenceCount ((z :: p) ++ a :: q) w : ZMod m)
    have hShort : ((z :: p) ++ q).length < n := by simp at hv ⊢; omega
    have hWild : FibersAtMost 1 L
        (fun w => (wildcardCount ((z :: p) ++ q) (z :: p).length w : ZMod m)) :=
      fibersAtMost_wildcardCount hL h0 _ _ (by simp) (hOrd _ hShort)
        (fun w hw => hIdx w (hw.trans_lt hShort))
    let others := (Finset.univ : Finset A).erase z
    have hOthers : FibersAtMost 1 L (fun w => ∑ a ∈ others, f a w) := by
      apply FibersAtMost.sum hL hDL
      intro a ha
      have ha' := Finset.ne_of_mem_erase ha
      exact fibersAtMost_starting_with_good hm hn hL h0 hOrd hIdx z hG hG0 hRep hz hGIdx
        (p ++ a :: q) (by simpa using hv)
    have e (w : List A) :
        (wildcardCount ((z :: p) ++ q) (z :: p).length w : ZMod m) -
          (∑ a ∈ others, f a w) = f z w := by
      rw [wildcardCount_eq_sum]
      push_cast
      change (∑ a : A, f a w) - (∑ a ∈ others, f a w) = f z w
      rw [← Finset.sum_erase_add (Finset.univ : Finset A) (fun a => f a w) (Finset.mem_univ z)]
      exact add_sub_cancel_left _ _
    exact (congrArg (FibersAtMost 1 L) (funext e)).mp (hWild.sub hL hDL hOthers)
termination_by labelCount z v
decreasing_by
  have h : z ≠ a := (Finset.ne_of_mem_erase ha).symm
  rw [heq]
  simp only [labelCount, List.countP_append, List.countP_cons, decide_eq_true_eq,
    ite_eq_right h, ↓reduceIte, Nat.add_zero]
  omega


private def optionalTest [DecidableEq A] (p : Option A) (a : A) : Bool :=
  decide (p = some a)

private def mergeTest [DecidableEq A] (p q : Option A) : Option A :=
  if p = q then p else none

private theorem optionalCount_some [DecidableEq A] (v w : List A) :
    subsequenceCountBy optionalTest (v.map some) w = subsequenceCount v w := by
  unfold subsequenceCount subsequenceCountBy
  rw [subsequenceWeight_map_pattern]
  congr 1
  funext b a
  simp [optionalTest]

private theorem optionalCount_none [DecidableEq A] (p : List (Option A)) (w : List A)
    (h : none ∈ p) : subsequenceCountBy optionalTest p w = 0 := by
  induction w generalizing p with
  | nil =>
    cases p with
    | nil => simp at h
    | cons b p => rfl
  | cons a w ih =>
    cases p with
    | nil => simp at h
    | cons b p =>
      rw [subsequenceCountBy_cons, ih _ h]
      rcases List.mem_cons.mp h with h | h
      · subst b
        simp [optionalTest]
      · simp [ih _ h]

private theorem map_some_filterMap [DecidableEq A] (p : List (Option A)) (h : none ∉ p) :
    (p.filterMap id).map some = p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases a with
    | none => simp at h
    | some a =>
      change some a :: (p.filterMap id).map some = _
      rw [ih (fun e => h (List.mem_cons_of_mem _ e))]

private theorem count_mul_shuffle [DecidableEq A] (p q w : List A) :
    subsequenceCount p w * subsequenceCount q w =
      ((overlappingShuffles mergeTest (p.map some) (q.map some)).map
        (fun t => subsequenceCountBy optionalTest t w)).sum := by
  let weight (p : Option A) (a : A) : ℕ := if optionalTest p a then 1 else 0
  have e (b c : Option A) (a : A) :
      weight (mergeTest b c) a = weight b a * weight c a := by
    by_cases he : b = c
    · subst c
      by_cases h : b = some a <;> simp [weight, mergeTest, optionalTest, h]
    · have h : ¬ (b = some a ∧ c = some a) := fun ⟨hb, hc⟩ => he (hb.trans hc.symm)
      by_cases hb : b = some a <;> by_cases hc : c = some a <;>
        simp_all [weight, mergeTest, optionalTest]
  rw [← optionalCount_some p w, ← optionalCount_some q w]
  exact subsequenceWeight_mul weight mergeTest e _ _ _

private theorem overlappingShuffles_length (merge : A → A → A) (p q t : List A)
    (h : t ∈ overlappingShuffles merge p q) : t.length ≤ p.length + q.length := by
  cases hp : p with
  | nil =>
    obtain rfl : t = q := by simpa [hp] using h
    simp
  | cons a p =>
    cases hq : q with
    | nil =>
      obtain rfl : t = a :: p := by simpa [hp, hq] using h
      simp
    | cons b q =>
      simp only [hp, hq, overlappingShuffles_cons_cons, List.mem_append, List.mem_map] at h
      rcases h with (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨r, hr, rfl⟩
      · have := overlappingShuffles_length merge p (b :: q) r hr
        simp only [List.length_cons] at *
        omega
      · have := overlappingShuffles_length merge (a :: p) q r hr
        simp only [List.length_cons] at *
        omega
      · have := overlappingShuffles_length merge p q r hr
        simp only [List.length_cons] at *
        omega
termination_by p.length + q.length
decreasing_by
  all_goals simp only [hp, hq, List.length_cons]
  all_goals omega

private theorem overlappingShuffles_decompose (merge : A → A → A) (z : A) (p q : List A) :
    ∃ rs, overlappingShuffles merge p (z :: q) = (p ++ z :: q) :: rs ∧
      ∀ t ∈ rs, t.length < p.length + q.length + 1 ∨
        ∃ x y, t = x ++ z :: y ∧ x.length < p.length := by
  induction p with
  | nil => exact ⟨[], by simp⟩
  | cons a p ih =>
    obtain ⟨rs, he, hrs⟩ := ih
    rw [overlappingShuffles_cons_cons, he]
    let before := (overlappingShuffles merge (a :: p) q).map (z :: ·)
    let merged := (overlappingShuffles merge p q).map (merge a z :: ·)
    refine ⟨((rs.map (a :: ·)) ++ before) ++ merged, by simp [before, merged], ?_⟩
    intro t ht
    simp only [List.mem_append, List.mem_map] at ht
    rcases ht with (⟨r, hr, rfl⟩ | hr) | hr
    · rcases hrs r hr with h | ⟨x, y, rfl, h⟩
      · left
        simp only [List.length_cons]
        omega
      · exact Or.inr ⟨a :: x, y, rfl, Nat.succ_lt_succ h⟩
    · change t ∈ (overlappingShuffles merge (a :: p) q).map (z :: ·) at hr
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
      exact Or.inr ⟨[], r, rfl, by simp⟩
    · change t ∈ (overlappingShuffles merge p q).map (merge a z :: ·) at hr
      obtain ⟨u, hu, h_eq⟩ := List.mem_map.mp hr
      have hlen := overlappingShuffles_length merge p q u hu
      left
      rw [← h_eq]
      simp only [List.length_cons]
      omega

private theorem fibersAtMost_including_good [Finite A] [DecidableEq A]
    {L : A → Language α} {n m : ℕ} (hm : 0 < m) (hn : 2 ≤ n)
    (hL : IsLabelCode L) (h0 : ∀ a, AtMost 0 (L a))
    (hOrd : OrdinaryCountsBelow n m L) (hIdx : IndexedCountsBelow n m m hm L)
    (z : A) {R : ℕ} {G : CappedRun z R → Language α} (hG : IsLabelCode G)
    (hG0 : ∀ c, AtMost 0 (G c))
    (hRep : ∀ c w, w ∈ G c ↔ ∃ k, min k R = c.1.val ∧
      w ∈ wordLanguage L (runLabels z (k, c.2)))
    (hz : AtMost 0 (L z)∗) (hGIdx : IndexedCountsBelow n m m hm G)
    (p q : List A) (hn_pq : p.length + q.length + 1 = n) :
    FibersAtMost 1 L (fun w => (subsequenceCount (p ++ z :: q) w : ZMod m)) := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  have hDL := atMost_labeledDomain h0
  cases hp : p with
  | nil =>
    exact fibersAtMost_starting_with_good hm hn hL h0 hOrd hIdx z hG hG0 hRep hz hGIdx q
      (by simpa [hp] using hn_pq)
  | cons a ps =>
    have hPlen : p.length < n := by omega
    have hQlen : (z :: q).length < n := by
      simp only [hp, List.length_cons] at hn_pq ⊢
      omega
    have hProduct := (hOrd p hPlen).mul hL hDL (hOrd (z :: q) hQlen)
    obtain ⟨rs, e, hrs⟩ := overlappingShuffles_decompose mergeTest (some z) (p.map some) (q.map some)
    let f (t : List (Option A)) (w : List A) := (subsequenceCountBy optionalTest t w : ZMod m)
    have hrCount (t : List (Option A)) (ht : t ∈ rs) : FibersAtMost 1 L (f t) := by
      by_cases ht' : none ∈ t
      · have e : f t = fun _ => 0 := funext fun w => by simp [f, optionalCount_none t w ht']
        rw [e]
        exact atMost_labeledFiber_const hDL 0
      · have ee : f t = fun w => (subsequenceCount (t.filterMap id) w : ZMod m) := by
          funext w
          simp only [f, ← optionalCount_some (t.filterMap id) w, map_some_filterMap t ht']
        rw [ee]
        rcases hrs t ht with hlt | ⟨x, y, he, hlen⟩
        · apply hOrd
          have hh := List.length_filterMap_le (f := id) (l := t)
          simp only [List.length_map, hn_pq] at hlt
          exact hh.trans_lt hlt
        · have hx : (x.filterMap id).length < p.length := by
            have hh := List.length_filterMap_le (f := id) (l := x)
            exact hh.trans_lt (by simpa using hlen)
          have htLen : t.length ≤ p.length + q.length + 1 := by
            have hh := overlappingShuffles_length mergeTest (p.map some)
              ((some z) :: q.map some) t (by rw [e]; exact List.mem_cons_of_mem _ ht)
            simpa only [List.length_map, List.length_cons, Nat.add_assoc] using hh
          by_cases hlt : t.length < n
          · exact hOrd _ ((List.length_filterMap_le (f := id) (l := t)).trans_lt hlt)
          · have hLt : (x.filterMap id).length + (y.filterMap id).length + 1 = n := by
              calc
                _ = (t.filterMap id).length := by
                  rw [he, List.filterMap_append, List.filterMap_cons, id_eq,
                    List.length_append, List.length_cons]
                  omega
                _ = t.length := by
                  simpa only [List.length_map] using congrArg List.length (map_some_filterMap t ht')
                _ = n := by omega
            rw [he, List.filterMap_append, List.filterMap_cons, id_eq]
            exact fibersAtMost_including_good hm hn hL h0 hOrd hIdx z hG hG0 hRep hz hGIdx
              (x.filterMap id) (y.filterMap id) hLt
    have hRest := FibersAtMost.listSum hL hDL rs f hrCount
    have hu (w : List A) :
        (subsequenceCount p w : ZMod m) * (subsequenceCount (z :: q) w : ZMod m) -
          (rs.map fun t => f t w).sum = (subsequenceCount (p ++ z :: q) w : ZMod m) := by
      have h := congrArg (fun x : ℕ => (x : ZMod m)) (count_mul_shuffle p (z :: q) w)
      simp only [Nat.cast_mul, Nat.cast_list_sum, List.map_map, Function.comp_def, List.map_cons] at h
      rw [e, List.map_cons, List.sum_cons, ← List.map_cons, ← List.map_append, optionalCount_some] at h
      exact sub_eq_of_eq_add h
    simpa only [hp] using (congrArg (FibersAtMost 1 L) (funext hu)).mp
      (hProduct.sub hL hDL hRest)
termination_by p.length
decreasing_by exact hx

/-- Every pattern that contains a label with a primitive representative has
height-one count fibers once the shorter-count and re-grouping cases hold. -/
theorem fibersAtMost_pattern_with_good [Finite A] [DecidableEq A]
    {L : A → Language α} {n m : ℕ} (hm : 0 < m) (hn : 2 ≤ n)
    (hL : IsLabelCode L) (h0 : ∀ a, AtMost 0 (L a))
    (rep : A → List α) (hOrd : OrdinaryCountsBelow n m L) (hIdx : IndexedCountsBelow n m m hm L)
    (grp : ∀ z, IsPrimitiveWord (rep z) →
      ∃ (R : ℕ) (G : CappedRun z R → Language α),
        IsLabelCode G ∧ (∀ c, AtMost 0 (G c)) ∧
        (∀ c w, w ∈ G c ↔ ∃ k, min k R = c.1.val ∧ w ∈ wordLanguage L (runLabels z (k, c.2))) ∧
        AtMost 0 (L z)∗ ∧ IndexedCountsBelow n m m hm G)
    (v : List A) (hv : v.length = n) (hg : ∃ z ∈ v, IsPrimitiveWord (rep z)) :
    FibersAtMost 1 L (fun w => (subsequenceCount v w : ZMod m)) := by
  obtain ⟨z, hz, hprim⟩ := hg
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hz
  obtain ⟨R, G, hG, hG0, hRep, hz, hGIdx⟩ := grp z hprim
  exact fibersAtMost_including_good hm hn hL h0 hOrd hIdx z hG hG0 hRep hz hGIdx p q
    (by simp only [List.length_append, List.length_cons] at hv; omega)

end StarHeight
