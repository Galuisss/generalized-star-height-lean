module

public import StarHeight.Counts
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Data.Fintype.Pigeonhole
public import OAI.Computability.StarHeight.PeriodicLanguages

/-! Periodic behavior of the finite modular count state on repeated inputs. -/

@[expose] public section

open scoped Computability
open List OAI.GeneralizedStarHeight.PeriodicTemplates

namespace StarHeight

variable {α A : Type*}

theorem positionSubsequenceCountFrom_cons [DecidableEq A] (b : A × ℕ × ℕ)
    (v : List (A × ℕ × ℕ)) (a : A) (w : List A) (i : ℕ) :
    positionSubsequenceCountFrom (b :: v) (a :: w) i =
      positionSubsequenceCountFrom (b :: v) w (i + 1) +
        if b.1 = a ∧ i % b.2.1 = b.2.2 % b.2.1
        then positionSubsequenceCountFrom v w (i + 1) else 0 := by
  simp only [positionSubsequenceCountFrom, List.zipIdx_cons, subsequenceCountBy_cons,
    decide_eq_true_eq]

private theorem positionSubsequenceCountFrom_eq_mod [DecidableEq A]
    (v : List (A × ℕ × ℕ)) (w : List A) (i d : ℕ)
    (h : ∀ p ∈ v, p.2.1 ∣ d) :
    positionSubsequenceCountFrom v w i = positionSubsequenceCountFrom v w (i % d) := by
  have e (k : ℕ) : positionSubsequenceCountFrom v w (i % d + d * k) =
      positionSubsequenceCountFrom v w (i % d) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, positionSubsequenceCountFrom_eq_of_dvd _ _ _ _ h, ih]
  simpa only [Nat.mod_add_div] using e (i / d)

private def modularCountState [DecidableEq A] (v : List (A × ℕ × ℕ)) (w : List A)
    {d m : ℕ} (hm : 0 < m) :
    Fin (v.length + 1) → Fin d → Fin m :=
  fun i j => ⟨positionSubsequenceCountFrom (v.drop i.val) w j.val % m, Nat.mod_lt _ hm⟩

private theorem modularCountState_congr_cons [DecidableEq A] (v : List (A × ℕ × ℕ))
    {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (h : ∀ p ∈ v, p.2.1 ∣ d)
    (a : A) (x y : List A)
    (he : modularCountState (d := d) v x hm = modularCountState v y hm) :
    modularCountState (d := d) v (a :: x) hm = modularCountState v (a :: y) hm := by
  have e (i : Fin (v.length + 1)) (j : ℕ) :
      positionSubsequenceCountFrom (v.drop i.val) x j % m =
        positionSubsequenceCountFrom (v.drop i.val) y j % m := by
    have h' : ∀ p ∈ v.drop i.val, p.2.1 ∣ d :=
      fun p hp => h p (List.mem_of_mem_drop hp)
    rw [positionSubsequenceCountFrom_eq_mod _ x _ _ h',
      positionSubsequenceCountFrom_eq_mod _ y _ _ h']
    exact congrArg (fun s => (s i ⟨j % d, Nat.mod_lt _ hd⟩).val) he
  funext i j
  apply Fin.ext
  change positionSubsequenceCountFrom (v.drop i.val) (a :: x) j.val % m =
    positionSubsequenceCountFrom (v.drop i.val) (a :: y) j.val % m
  cases hp : v.drop i.val with
  | nil => rfl
  | cons b p =>
    have hi : i.val < v.length := by
      have hl := congrArg List.length hp
      simp only [List.length_drop, List.length_cons] at hl
      omega
    have ht : v.drop (i.val + 1) = p := by
      rw [← List.drop_drop, hp]
      rfl
    have e₀ := e i (j.val + 1)
    have e₁ := e ⟨i.val + 1, by omega⟩ (j.val + 1)
    simp only [hp] at e₀
    dsimp at e₁
    rw [ht] at e₁
    rw [positionSubsequenceCountFrom_cons, positionSubsequenceCountFrom_cons]
    split
    · exact Nat.ModEq.add e₀ e₁
    · simpa only [Nat.add_zero] using e₀

/-- All position-constrained count residues are ultimately periodic on repetitions of one letter. -/
theorem positionSubsequenceCount_replicate_eventually_periodic [DecidableEq A]
    (v : List (A × ℕ × ℕ)) (a : A)
    (hpos : ∀ p ∈ v, 0 < p.2.1) {m : ℕ} (hm : 0 < m) :
    ∃ N period : ℕ, 0 < period ∧ ∀ n, N ≤ n → ∀ q,
      positionSubsequenceCount v (List.replicate (n + q * period) a) % m =
        positionSubsequenceCount v (List.replicate n a) % m := by
  let d := (v.map fun p => p.2.1).prod
  have hd : 0 < d := by
    have H (l : List ℕ) (h : ∀ n ∈ l, 0 < n) : 0 < l.prod := by
      induction l with
      | nil => simp
      | cons n l ih =>
        exact Nat.mul_pos (h n (by simp)) (ih fun n hn => h n (List.mem_cons_of_mem _ hn))
    apply H
    intro n hn
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
    exact hpos p hp
  have hdvd : ∀ p ∈ v, p.2.1 ∣ d :=
    fun p hp => List.dvd_prod (List.mem_map_of_mem hp)
  let s (n : ℕ) := modularCountState (d := d) v (List.replicate n a) hm
  have step (i j : ℕ) (e : s i = s j) : s (i + 1) = s (j + 1) := by
    simp only [s, List.replicate_succ]
    exact modularCountState_congr_cons v hd hm hdvd a _ _ e
  have hrepeat : ∃ i j, i < j ∧ s i = s j := by
    obtain ⟨i, j, h, e⟩ := Finite.exists_ne_map_eq_of_infinite s
    rcases (Nat.lt_or_gt_of_ne h) with hij | hji
    · exact ⟨i, j, hij, e⟩
    · exact ⟨j, i, hji, e.symm⟩
  obtain ⟨i, j, hlt, he⟩ := hrepeat
  let p := j - i
  have hdiff : i + p = j := by omega
  have hshift (k : ℕ) : s (i + k) = s (j + k) := by
    induction k with
    | zero => simpa using he
    | succ k ih => exact step _ _ ih
  refine ⟨i, p, by omega, ?_⟩
  intro n hn q
  have H (x : ℕ) (hx : i ≤ x) : s (x + p) = s x := by
    have e := (hshift (x - i)).symm
    rw [show j + (x - i) = x + p by omega, show i + (x - i) = x by omega] at e
    exact e
  have He : s (n + q * p) = s n := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, H _ (by omega), ih]
  exact congrArg (fun t => (t ⟨0, by omega⟩ ⟨0, hd⟩).val) He

/-- The full position-constrained count theorem for a prefix code with a single codeword. -/
theorem atMost_one_positionSubsequenceCount_fiber_single_code [DecidableEq α] (u : List α)
    (v : List (Codeword ({u} : Language α) × ℕ × ℕ))
    (hpos : ∀ p ∈ v, 0 < p.2.1) {m : ℕ} (hm : 0 < m) (r : ℕ) :
    AtMost 1 (positionSubsequenceCountFiber ({u} : Language α) v m r) := by
  let P : Language α := {u}
  let a : Codeword P := ⟨u, rfl⟩
  let S (n : ℕ) := positionSubsequenceCount v (List.replicate n a) % m = r
  obtain ⟨N, p, hp, hper⟩ := positionSubsequenceCount_replicate_eventually_periodic v a hpos hm
  have h := accepted_height [] u [] S N p hp (fun n hn q => by simp only [S, hper n hn q])
  have he : positionSubsequenceCountFiber P v m r = accepted [] u [] S := by
    ext w
    change (∃ l : List (Codeword P), decode P l = w ∧ positionSubsequenceCount v l % m = r) ↔
      ∃ n, S n ∧ w = [] ++ wordPower u n ++ []
    have hd (n : ℕ) : decode P (List.replicate n a) = wordPower u n := by
      simp [decode, wordPower_replicate, a]
    constructor
    · rintro ⟨l, rfl, hl⟩
      have e : l = List.replicate l.length a := by
        apply List.eq_replicate_iff.mpr
        refine ⟨rfl, fun b _ => ?_⟩
        exact Subtype.ext (show b.val = u from b.property)
      refine ⟨l.length, ?_, ?_⟩
      · rw [e] at hl
        simpa [S] using hl
      · simpa only [List.nil_append, List.append_nil, ← hd] using congrArg (decode P) e
    · rintro ⟨n, hn, e⟩
      exact ⟨List.replicate n a, by simpa [hd] using e.symm, hn⟩
  change AtMost 1 (positionSubsequenceCountFiber P v m r)
  rw [he]
  exact h

end StarHeight
