module

public import StarHeight.Bridges
public import StarHeight.Run

/-! Concrete record update and action through a sequence of early padding
blocks. All state equations refer to the canonical word computation. -/

@[expose] public section
open OAI.GeneralizedStarHeight LocalMarkers WordIntervals
open scoped Classical

namespace StarHeight.Record
open EpisodeTuple EarlyState DeepTracking

variable {α P M W : Type*} [Monoid M] [Fintype M] [AddCommGroup W] {g d N : ℕ}
  (T : FreeMonoid α →* M) (f : ℤ → α) (L : Layout P g d N (Fintype.card M))

noncomputable def allPure (d N : ℕ) (f : ℤ → α) (s : ℤ) :=
  decide (SmallPeriodic d f s (s+N))

theorem extend_pure {s : ℤ} {p : P} (hs : allPure d N f s = true)
    (hp : p ∈ feasible f L s 1) : SmallPeriodic d f s (s+N+L.position p) := by
  have hh := of_decide_eq_true hs
  have he := L.interior p
  have hl := L.sorted (Fin.zero_le (L.index p).castSucc)
  have hr := (L.sorted (Fin.le_last (L.index p).succ)).trans L.short
  rw [L.start] at hl
  unfold Interior at he
  dsimp only at he
  have h₀ : 0 ≤ 2 * ((Fintype.card M):ℤ) * d := by positivity
  have h₁ := sq_nonneg (d:ℤ)
  have h := interlaced_periods (f := f) (d := d) (n := 1) (a := s) (b := s+L.position p)
    (N := N) (by decide) (by exact_mod_cast L.block) (by omega) (by omega) (by omega)
    (by intro i; fin_cases i;simpa) hp
  simpa only [Nat.cast_one,one_mul,add_right_comm s (N:ℤ) (L.position p)] using h

/-- A record with no surviving offset always clears, even if it was open
on entry. The predicate uses the short prefix of the next episode. -/
noncomputable def join (s : ℤ) :=
  advance T f L.boundary s (s+N) (feasible f L s 1) (allPure d N f s)

theorem join_empty {s : ℤ} (h : feasible f L s 1 = ∅) (r : Option (Record P M g)) :
    join T f L s r = none := by
  cases r with
  | none => simp [join,advance,h,retain,atBoundary]
  | some r => simp [join,advance,h,retain,intersect]

variable (B : Run α W (Space M) (Option (Record P M g))) (e : ℤ)

def LinearBlocks (s : ℤ) (n : ℕ) : Prop :=
  ∀ i < n, let t := s + (i:ℤ)*N
           B.next f t = t + N ∧
           DeepStop.SkippedAt B.terminal f t ∧
           ∀ x, B.state f e x (t+N) = EarlyState.L (product T f t (t+N)) (B.state f e x t)

theorem cross_blocks (hjoin : B.advance f = join T f L)
    {s : ℤ} (hs : B.Reach f s) (hr : B.record f s = none)
    {n : ℕ} (hb : LinearBlocks T f (N := N) B e s n) :
    let t := s+(n:ℤ)*N
    B.Reach f t ∧ B.record f t = chain T f L (allPure d N f) s n ∧
      ∀ x, B.state f e x t = EarlyState.L (product T f s t) (B.state f e x s) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero,hs,hr,chain, true_and]
    intro x
    simp
  | succ n ih =>
    obtain ⟨ht,hr',ha⟩ := ih (fun i hi => hb i (by omega))
    obtain ⟨hn,hskip,hstep⟩ := hb n (by omega)
    let t := s+(n:ℤ)*N
    have hreach : B.Reach f (t+N) := Boundaries.advance ht hskip hn (hn ▸ B.positive f t)
    have hrec := B.record_step f ht
    rw [hn,hjoin,hr'] at hrec
    dsimp only
    rw [show s+((n.succ:ℕ):ℤ)*N=t+N by unfold t;push_cast;ring]
    refine ⟨hreach,hrec,fun x => ?_⟩
    rw [hstep,ha,L_append,product_append T f (show s ≤ t by
      exact le_add_of_nonneg_right (by positivity)) (by omega : t ≤ t+N)]

theorem cross_effective (hjoin : B.advance f = join T f L)
    {s : ℤ} (hs : B.Reach f s) (hr : B.record f s = none)
    {n : ℕ} (hb : LinearBlocks T f (N := N) B e s n) (p : P) (hp : p ∈ feasible f L s n) :
    let t := s+(n:ℤ)*N
    B.Reach f t ∧ effective T f L t (B.record f t) =
      extendedTuple T f L.boundary s ((n:ℤ)*N) (L.index p) ∧
      ∀ x, B.state f e x t = EarlyState.L (product T f s t) (B.state f e x s) := by
  obtain ⟨ht,hrec,hact⟩ := cross_blocks T f L B e hjoin hs hr hb
  refine ⟨ht,?_,hact⟩
  rw [hrec]
  exact chain_effective T f L (allPure d N f) (fun _ _ => extend_pure f L) s n p hp

end StarHeight.Record
