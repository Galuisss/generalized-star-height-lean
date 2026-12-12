module

public import StarHeight.CountsGrouping

/-! Fixed-width grouping transfers independent position tests to ordinary counts. -/

@[expose] public section

open List
open scoped BigOperators Computability

namespace StarHeight

universe u
variable {A α : Type u} {B C R : Type*}

abbrev FullBlock (A : Type*) (d : ℕ) := {w : List A // w.length = d}
abbrev ShortBlock (A : Type*) (d : ℕ) := {w : List A // w.length < d}

instance [Finite A] (d : ℕ) : Finite (FullBlock A d) :=
  ((List.finite_length_le A d).subset (fun _ (h : _ = d) => h.le)).to_subtype

instance [Finite A] (d : ℕ) : Finite (ShortBlock A d) :=
  ((List.finite_length_le A d).subset (fun _ (h : _ < d) => h.le)).to_subtype

theorem exists_fullBlocks (d : ℕ) (hd : 0 < d) (w : List A) :
    ∃ bs : List (FullBlock A d), ∃ r : ShortBlock A d, w = (bs.map Subtype.val).flatten ++ r.val := by
  by_cases h : w.length < d
  · exact ⟨[], ⟨w, h⟩, rfl⟩
  · have hlen : (w.take d).length = d := (List.length_take ..).trans (min_eq_left (by omega))
    obtain ⟨bs, r, he⟩ := exists_fullBlocks d hd (w.drop d)
    exact ⟨⟨w.take d, hlen⟩ :: bs, r, by
      simp only [List.map_cons, List.flatten_cons, List.append_assoc]
      rw [← he, List.take_append_drop]⟩
termination_by w.length
decreasing_by simp only [List.length_drop]; omega

theorem fullBlock_labelCode {L : A → Language α} (hL : IsLabelCode L) {d : ℕ} (hd : 0 < d) :
    IsLabelCode (fun b : FullBlock A d => wordLanguage L b.val) := by
  refine ⟨?_, ?_⟩
  · intro b h
    have e : b.val = [] := hL.wordLanguage_empty h
    have := b.property
    simp [e] at this
    omega
  · intro b c x y hx hy h
    obtain ⟨hpre, e⟩ := hL.wordLanguage_prefix hx hy h
    have hbc : b.val = c.val := hpre.eq_of_length (b.property.trans c.property.symm)
    exact ⟨Subtype.ext hbc, e hbc⟩

private def zipIdxMod (d : ℕ) (w : List A) (i : ℕ := 0) : List (A × ℕ) :=
  (w.zipIdx i).map (fun p => (p.1, p.2 % d))

private theorem zipIdxMod_period (d : ℕ) (w : List A) (i : ℕ) :
    zipIdxMod d w (i + d) = zipIdxMod d w i := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    simp only [zipIdxMod, List.zipIdx_cons, List.map_cons, Nat.add_mod_right,
      show i + d + 1 = (i + 1) + d by omega]
    exact congrArg ((a, i % d) :: ·) (ih (i + 1))

private theorem zipIdxMod_fullBlocks (d : ℕ) (bs : List (FullBlock A d)) (r : List A) :
    zipIdxMod d ((bs.map Subtype.val).flatten ++ r) =
      bs.flatMap (fun b => zipIdxMod d b.val) ++ zipIdxMod d r := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, List.append_assoc]
    rw [show zipIdxMod d (b.val ++ ((bs.map Subtype.val).flatten ++ r)) =
      zipIdxMod d b.val ++ zipIdxMod d ((bs.map Subtype.val).flatten ++ r) (0 + b.val.length) by
      simp only [zipIdxMod, List.zipIdx_append, List.map_append], b.property, zipIdxMod_period, ih]

private theorem subsequenceCountBy_cast [Semiring R] (test : B → A → Bool)
    (v : List B) (w : List A) :
    (subsequenceCountBy test v w : R) =
      subsequenceWeight (fun b a => if test b a then 1 else 0) v w := by
  induction w generalizing v with
  | nil => cases v <;> simp
  | cons a w ih =>
    cases v with
    | nil => simp
    | cons b v =>
      rw [subsequenceCountBy_cons, subsequenceWeight_cons, Nat.cast_add, ih (b :: v)]
      cases test b a <;> simp [ih v]

private theorem mod_test_eq [DecidableEq A] (d : ℕ) (v : List (A × ℕ × ℕ))
    (hdiv : ∀ p ∈ v, p.2.1 ∣ d) (w : List A) :
    positionSubsequenceCount v w =
      subsequenceCountBy
        (fun p a => decide (p.1 = a.1 ∧ a.2 % p.2.1 = p.2.2 % p.2.1)) v (zipIdxMod d w) := by
  let test (p : A × ℕ × ℕ) (a : A × ℕ) :=
    decide (p.1 = a.1 ∧ a.2 % p.2.1 = p.2.2 % p.2.1)
  have e : subsequenceCountBy test v (zipIdxMod d w) =
      subsequenceCountBy (fun p (a : A × ℕ) => test p (a.1, a.2 % d)) v (w.zipIdx 0) :=
    subsequenceWeight_map_word _ _ _ _
  change subsequenceCountBy test v (w.zipIdx 0) = subsequenceCountBy test v _
  rw [e]
  apply subsequenceCountBy_congr
  intro b hb a _
  have he : a.2 % d % b.2.1 = a.2 % b.2.1 := Nat.mod_mod_of_dvd _ (hdiv b hb)
  simp only [test, he]

private theorem fibersAtMost_subsequenceWeight_flatMap_append [Finite A] [DecidableEq A]
    {L : A → Language α} (hL : IsLabelCode L) (hD : AtMost 1 (⨆ a, L a)∗)
    {m : ℕ} [NeZero m] {n : ℕ}
    (h : ∀ v : List A, v.length ≤ n →
      FibersAtMost 1 L (fun w => (subsequenceCount v w : ZMod m)))
    (weight : B → C → ZMod m) (expand : A → List C) (v : List B) (hv : v.length ≤ n)
    (suffix : List C) :
    FibersAtMost 1 L (fun w => subsequenceWeight weight v (w.flatMap expand ++ suffix)) := by
  classical
  let f (p : List B × List B) (w : List A) := subsequenceWeight weight p.1 (w.flatMap expand) *
    subsequenceWeight weight p.2 suffix
  have hp (p : List B × List B) (hp : p ∈ prefixSuffixCuts v) : FibersAtMost 1 L (f p) := by
    have he := congrArg List.length ((mem_prefixSuffixCuts p v).mp hp)
    simp only [List.length_append] at he
    exact (fibersAtMost_subsequenceWeight_flatMap hL hD h weight expand p.1 (by omega)).map
      hL hD (fun a => a * subsequenceWeight weight p.2 suffix)
  let cuts := (prefixSuffixCuts v).attach
  have e (w : List A) : subsequenceWeight weight v (w.flatMap expand ++ suffix) =
      (cuts.map (fun p => f p.val w)).sum := by
    rw [show (cuts.map (fun p => f p.val w)) = (prefixSuffixCuts v).map (fun p => f p w) from
      List.attach_map_val (l := prefixSuffixCuts v) (f := fun p => f p w)]
    exact subsequenceWeight_append weight v (w.flatMap expand) suffix
  have hw (l : List {p // p ∈ prefixSuffixCuts v}) :
      FibersAtMost 1 L (fun w => (l.map (fun p => f p.val w)).sum) := by
    induction l with
    | nil => exact atMost_labeledFiber_const hD 0
    | cons p l ih =>
      intro r
      exact AtMost.labeledFiber_finite_map hL (ι := Bool)
        (f := fun i w => if i then f p.val w else (l.map (fun p => f p.val w)).sum) hD
        (fun i => Bool.rec ih (hp p.val p.property) i) (fun v => v true + v false) r
  exact (congrArg (FibersAtMost 1 L) (funext e)).mpr (hw cuts)

/-- Group at a common multiple of the position moduli. All tests are internal to
the selected blocks, so counts on patterns of at most the same length suffice. -/
theorem fibersAtMost_positionSubsequenceCount_of_fullBlocks [Finite A] [DecidableEq A]
    {L : A → Language α} (hL : IsLabelCode L) (h0 : ∀ a, AtMost 0 (L a))
    {m d : ℕ} [NeZero m] (hd : 0 < d)
    (v : List (A × ℕ × ℕ)) (hdiv : ∀ p ∈ v, p.2.1 ∣ d)
    (h : ∀ p : List (FullBlock A d), p.length ≤ v.length →
      FibersAtMost 1 (fun b => wordLanguage L b.val) (fun w => (subsequenceCount p w : ZMod m))) :
    FibersAtMost 1 L (fun w => (positionSubsequenceCount v w : ZMod m)) := by
  classical
  let LP (b : FullBlock A d) := wordLanguage L b.val
  have hLP : IsLabelCode LP := fullBlock_labelCode hL hd
  have hD : AtMost 1 (⨆ b, LP b)∗ := atMost_labeledDomain (fun b => atMost_wordLanguage h0 b.val)
  let F (b : ShortBlock A d) (w : List (FullBlock A d)) : ZMod m :=
    positionSubsequenceCount v ((w.map Subtype.val).flatten ++ b.val)
  have hF (b : ShortBlock A d) : FibersAtMost 1 LP (F b) := by
    let test (p : A × ℕ × ℕ) (a : A × ℕ) :=
      decide (p.1 = a.1 ∧ a.2 % p.2.1 = p.2.2 % p.2.1)
    have e (w : List (FullBlock A d)) : F b w =
        subsequenceWeight (fun p a => if test p a then 1 else 0) v
          (w.flatMap (fun b => zipIdxMod d b.val) ++ zipIdxMod d b.val) := by
      dsimp [F, test]
      rw [mod_test_eq d v hdiv, zipIdxMod_fullBlocks, subsequenceCountBy_cast]
    rw [show F b = _ from funext e]
    exact fibersAtMost_subsequenceWeight_flatMap_append hLP hD h _ _ v le_rfl _
  intro r
  have eq : labeledFiber L (fun w => (positionSubsequenceCount v w : ZMod m)) r =
      ⨆ b : ShortBlock A d, labeledFiber LP (F b) r * wordLanguage L b.val := by
    ext w
    rw [mem_labeledFiber, Language.mem_iSup]
    constructor
    · rintro ⟨p, hp, he⟩
      obtain ⟨u, b, e⟩ := exists_fullBlocks d hd p
      rw [e, wordLanguage_append, ← List.flatMap_def,
        wordLanguage_flatten_map] at hp
      obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hp
      refine ⟨b, x, ⟨u, hx, ?_⟩, y, hy, rfl⟩
      change (positionSubsequenceCount v ((u.map Subtype.val).flatten ++ b.val) : ZMod m) = r
      rwa [← e]
    · rintro ⟨b, x, ⟨u, hx, he⟩, y, hy, rfl⟩
      refine ⟨(u.map Subtype.val).flatten ++ b.val, ?_, he⟩
      rw [wordLanguage_append, ← List.flatMap_def, wordLanguage_flatten_map]
      exact Language.append_mem_mul hx hy
  rw [eq]
  exact AtMost.iSup fun b => (hF b r).mul ((atMost_wordLanguage h0 _).mono (by decide))

end StarHeight
