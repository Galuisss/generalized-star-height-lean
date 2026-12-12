module

public import StarHeight.EarlyState

/-! Section 8. A record stores the surviving slots, the original interval products
and a running product from each original boundary to the new origin. -/

@[expose] public section

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers
open scoped Classical
namespace StarHeight
open EpisodeTuple
variable {α M P : Type*} {g N d : ℕ}

structure Record (P M : Type*) (g : ℕ) where
  slots : Set P
  early : Fin g → M
  past : Fin g → M
  deriving Fintype

namespace Record
variable [Monoid M]
variable (T : FreeMonoid α →* M) (f : ℤ → α) (β : Fin (g+1) → ℤ)

/-- Semantic record after a nonempty chain, with arbitrary hypothetical slots. -/
def atBoundary (s t : ℤ) (S : Set P) : Record P M g :=
  ⟨S,fun i => product T f (s+β i.castSucc) (s+β i.succ),
    fun i => product T f (s+β i.castSucc) t⟩

def intersect (r : Record P M g) (S : Set P) (a : M) : Record P M g :=
  ⟨r.slots ∩ S,r.early,fun i => r.past i * a⟩

noncomputable def retain (r : Record P M g) : Option (Record P M g) :=
  if r.slots.Nonempty then some r else none

/-- If an intersection becomes empty the next record starts on a later step. -/
noncomputable def advance (s t : ℤ) (S : Set P) (pure : Bool) : Option (Record P M g) → Option (Record P M g)
  | none => if pure then none else (atBoundary T f β s t S).retain
  | some r => (r.intersect S (product T f s t)).retain

theorem intersect_boundary (s t u : ℤ) (S S' : Set P)
    (ht : ∀ i : Fin g, s + β i.castSucc ≤ t) (hu : t ≤ u) :
    (atBoundary T f β s t S).intersect S' (product T f t u) =
    atBoundary T f β s u (S ∩ S') := by
  unfold intersect atBoundary
  congr 1
  funext i
  exact (product_append T f (ht i) hu).symm

/-- Reconstruct the single long coordinate and the unchanged coordinates. -/
def valueAt (r : Record P M g) (t : ℤ) (i l : Fin g) : M :=
  if l < i then r.early l else
    if i = l then r.past i * product T f t (t+β i.succ)
    else product T f (t+β l.castSucc) (t+β l.succ)

theorem valueAt_boundary (s t : ℤ) (S : Set P)
    (hb : ∀ i : Fin g, s + β i.castSucc ≤ s+t) (h₀ : ∀ j, 0 ≤ β j) (i : Fin g) :
    valueAt T f β (atBoundary T f β s (s+t) S) (s+t) i =
      extendedTuple T f β s t i := by
  funext l
  rcases lt_trichotomy l i with h|rfl|h
  · rw [tuple_before _ _ _ _ _ h]
    simp [valueAt,atBoundary,h]
  · rw [tuple_active]
    simpa [valueAt,atBoundary] using (product_append T f (hb l)
      (le_add_of_nonneg_right (h₀ l.succ))).symm
  · rw [tuple_after _ _ _ _ _ h]
    simp [valueAt,not_lt_of_ge h.le,h.ne]

structure Layout (P : Type*) (g d N m : ℕ) where
  index : P → Fin g
  position : P → ℤ
  boundary : Fin (g+1) → ℤ
  sorted : Monotone boundary
  start : boundary 0 = 0
  short : boundary (Fin.last g) ≤ N
  interior : ∀ p, Interior d m boundary (index p) (position p)
  width : ∀ p q, (d : ℤ)^2 + |position q - position p| ≤ N
  block : 0 < N
  divisibility : ∀ p, 0 < p → p < d → p * m.factorial ∣ N

variable [Fintype M] (L : Layout P g d N (Fintype.card M))

def feasible (s : ℤ) (n : ℕ) : Set P :=
  {p | ∀ k : Fin n, SmallPeriodic d f (s + L.position p + (k.val : ℤ)*N)
    (s + L.position p + (k.val + 1 : ℕ)*N)}

omit [Monoid M] in
theorem feasible_succ (s : ℤ) (n : ℕ) :
    feasible f L s (n+1) = feasible f L s n ∩ feasible f L (s+(n : ℤ)*N) 1 := by
  ext p
  constructor
  · intro h
    refine ⟨fun k => h k.castSucc,?_⟩
    intro k
    have hk : k.val = 0 := by omega
    have q := h (Fin.last n)
    simp only [Fin.val_last,Nat.cast_add,Nat.cast_one] at q
    simp only [hk,Nat.cast_zero,zero_mul,add_zero,zero_add,Nat.cast_one,one_mul]
    convert q using 1 <;> ring
  · rintro ⟨h,k⟩ i
    refine Fin.lastCases ?_ (fun j => h j) i
    have q := k 0
    simp only [Fin.val_zero,Nat.cast_zero,zero_mul,add_zero,zero_add,Nat.cast_one,one_mul] at q
    simp only [Fin.val_last,Nat.cast_add,Nat.cast_one]
    convert q using 1 <;> ring

noncomputable def effective (t : ℤ) (r : Option (Record P M g)) : Fin g → M :=
  match r with
  | some r => if h : r.slots.Nonempty then
      valueAt T f L.boundary r t (L.index h.choose)
    else fun i => product T f (t+L.boundary i.castSucc) (t+L.boundary i.succ)
  | none => fun i => product T f (t+L.boundary i.castSucc) (t+L.boundary i.succ)

theorem effective_unique (s : ℤ) (n : ℕ) (hn : 0 < n) (p : P) (hp : p ∈ feasible f L s n) :
    effective T f L (s+(n : ℤ)*N)
      (some (atBoundary T f L.boundary s (s+(n : ℤ)*N) (feasible f L s n))) =
    extendedTuple T f L.boundary s ((n : ℤ)*N) (L.index p) := by
  have hs : (feasible f L s n).Nonempty := ⟨p,hp⟩
  let r := atBoundary T f L.boundary s (s+(n : ℤ)*N) (feasible f L s n)
  have hr : r.slots.Nonempty := hs
  have hN : (N : ℤ) ≤ (n : ℤ)*N := by exact_mod_cast Nat.le_mul_of_pos_left _ hn
  rw [effective,dite_eq_left hr,valueAt_boundary]
  · exact extendedTuple_unique T L.boundary L.sorted s L.block L.divisibility
      (L.interior hr.choose) (L.interior p) (L.width _ _) hr.choose_spec hp
  · intro i
    have := (L.sorted (Fin.le_last i.castSucc)).trans L.short
    omega
  · intro j
    exact L.start ▸ L.sorted (Fin.zero_le j)

theorem effective_empty (s : ℤ) (i : Fin g) :
    effective T f L s none = extendedTuple T f L.boundary s 0 i := by
  funext l
  simp [effective, extendedTuple, extendedBoundary]

end Record
end StarHeight
