module

public import StarHeight.DeepPads
public import StarHeight.Returns
public import StarHeight.PowersRead

@[expose] public section

namespace StarHeight.DeepPads

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers
open scoped Computability

variable {α : Type*} {d N : ℕ} {legal : (ℤ → α) → ℤ → Prop} {f v : ℤ → α}

/-- A physical padding list with its individual block boundaries restored. -/
def AtBlocks (d N : ℕ) (legal : (ℤ → α) → ℤ → Prop)
    (f : ℤ → α) (a : ℤ) (n : ℕ) : Prop :=
  ∀ j : ℕ, j < n → piece f (a + (j : ℤ) * N) (a + ((j + 1 : ℕ) : ℤ) * N) ∈
    padding d N legal

theorem flatten_lengths {xs : List (List α)}
    (H : ∀ x ∈ xs, x ∈ padding d N legal) :
    xs.flatten.length = xs.length * N := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [size (H x List.mem_cons_self), ih (fun y hy => H y (List.mem_cons_of_mem _ hy)), add_comm]

/-- Any factorization into padding words yields the bounds of the fixed-length
padding blocks in ambient coordinates. -/
theorem atBlocks_of_star {a b : ℤ} (hab : a ≤ b)
    (hStar : piece f a b ∈ (padding d N legal)∗) :
    ∃ n : ℕ, b = a + (n : ℤ) * N ∧ AtBlocks d N legal f a n := by
  obtain ⟨xs, hw, H⟩ := Language.mem_kstar.mp hStar
  clear hStar
  have hLen := length_piece (f := f) hab
  rw [hw, flatten_lengths H, Nat.cast_mul] at hLen
  have he : b = a + (xs.length : ℤ) * N := by omega
  refine ⟨xs.length, he, ?_⟩
  clear hLen he
  induction xs generalizing a with
  | nil => intro j hj; simp at hj
  | cons x xs ih =>
    simp only [List.flatten_cons] at hw
    have hx := H x List.mem_cons_self
    obtain ⟨hCut, hHead, hRest⟩ := Powers.split_piece hab hw
    rw [size hx] at hCut hHead hRest
    have hAt := ih hCut hRest (fun y hy => H y (List.mem_cons_of_mem _ hy))
    intro j hj
    cases j with
    | zero =>
      change piece f (a + 0 * (N : ℤ)) (a + 1 * (N : ℤ)) ∈ padding d N legal
      rwa [zero_mul, add_zero, one_mul, hHead]
    | succ j =>
      have ht := hAt j (by simp only [List.length_cons] at hj; omega)
      have h₁ : a + (N : ℤ) + (j : ℤ) * N = a + ((j + 1 : ℕ) : ℤ) * N := by push_cast; ring
      have h₂ : a + (N : ℤ) + ((j + 1 : ℕ) : ℤ) * N = a + ((j + 1 + 1 : ℕ) : ℤ) * N := by
        push_cast
        ring
      rwa [h₁, h₂] at ht

theorem atBlocks_mem_star {a : ℤ} {n : ℕ} (H : AtBlocks d N legal f a n) :
    piece f a (a + (n : ℤ) * N) ∈ (padding d N legal)∗ := by
  induction n with
  | zero => simpa [piece, WordIntervals.segment] using Language.nil_mem_kstar (padding d N legal)
  | succ n ih =>
    have hw := ih (fun j hj => H j (by omega))
    have hLast := H n (by omega)
    have hs : a ≤ a + (n : ℤ) * N := by
      have h : (0 : ℤ) ≤ (n : ℤ) * N := by positivity
      omega
    have he : a + (n : ℤ) * N ≤ a + ((n + 1 : ℕ) : ℤ) * N := by
      push_cast
      have hp : (0 : ℤ) ≤ N := by positivity
      nlinarith
    rw [piece_append _ hs he]
    exact mem_star_append hw (mem_star_single hLast)

/-- If the join phase stays legal, any prefix of the available continuation
cut at whole restart lengths is an actual padding word in the starred language. -/
theorem continuous_blocks_mem_star
    (hCov : ∀ (u : ℤ → α) s, legal u s ↔ legal (fun i => u (i + s)) 0)
    (hv : DeepCross.ShortPeriod d v)
    {a : ℤ} {n : ℕ}
    (hLegal : ∀ j : ℕ, j < n → legal v (a + (j : ℤ) * N))
    (hAgrees : AgreesOn f v a (a + (n : ℤ) * N)) :
    piece f a (a + (n : ℤ) * N) ∈ (padding d N legal)∗ := by
  apply atBlocks_mem_star
  intro j hj
  have hLen : (a + ((j + 1 : ℕ) : ℤ) * N) - (a + (j : ℤ) * N) = N := by
    push_cast
    ring
  apply (mem_padding_piece hCov hLen).mpr
  refine ⟨v, hv, hLegal j hj, fun x hx hx' => hAgrees x ?_ ?_⟩
  · have hl : (0 : ℤ) ≤ (j : ℤ) * N := by positivity
    omega
  · have he : ((j + 1 : ℕ) : ℤ) * N ≤ (n : ℤ) * N := by
      gcongr
      exact_mod_cast Nat.succ_le_of_lt hj
    omega

end StarHeight.DeepPads
