module

public import StarHeight.Record

/-! A sender crossing a string of small periodic blocks reconstructs its
extended tuple even when pure initial bridges leave no record. -/

@[expose] public section
open OAI.GeneralizedStarHeight LocalMarkers WordIntervals
open StarHeight.EpisodeTuple
namespace StarHeight.Record

variable {α P M : Type*} [Monoid M] [Fintype M] {g d N : ℕ}
  (T : FreeMonoid α →* M) (f : ℤ → α) (L : Layout P g d N (Fintype.card M))

theorem omit_pure {s t : ℤ} (ht : 0 ≤ t) (p : P)
    (hp : SmallPeriodic d f s (s + N + L.position p)) :
    extendedTuple T f L.boundary s (N+t) (L.index p) =
      extendedTuple T f L.boundary (s+N) t (L.index p) := by
  obtain ⟨v,a,ha,had,hper,he⟩ := hp
  obtain ⟨q,hq⟩ := L.divisibility a ha had
  have hN : (N:ℤ) = (q*(Fintype.card M).factorial : ℕ) * (a:ℤ) := by
    rw [hq]
    push_cast
    ring
  have hv : Function.Periodic v (N:ℤ) := hN.symm ▸ hper.nat_mul (q*(Fintype.card M).factorial)
  have hi := L.interior p
  have hma : (Fintype.card M:ℤ)*a ≤ 2*(d:ℤ)^2 + 2*Fintype.card M*d := by
    have := mul_le_mul_of_nonneg_left (show (a:ℤ) ≤ d by omega)
      (show (0:ℤ) ≤ Fintype.card M by positivity)
    nlinarith [sq_nonneg (d:ℤ)]
  obtain ⟨hl,hr⟩ := hi
  have hpos : (0:ℤ) ≤ (Fintype.card M:ℤ)*a := by positivity
  have hb (i) : 0 ≤ L.boundary i := L.start ▸ L.sorted (Fin.zero_le i)
  funext l
  rcases lt_trichotomy l (L.index p) with h|h|h
  · rw [tuple_before _ _ _ _ _ h,tuple_before _ _ _ _ _ h]
    have h₁ := hb l.castSucc
    have h₂ : L.boundary l.succ ≤ L.boundary (L.index p).castSucc := L.sorted h
    have h₃ := L.sorted (Fin.castSucc_le_succ l)
    have hleft := product_congr T (f := f) (g := v)
      (show s+L.boundary l.castSucc ≤ s+L.boundary l.succ by omega)
      (fun i h₁ h₂ => he i (by omega) (by omega))
    have hright := product_congr T (f := f) (g := v)
      (show s+N+L.boundary l.castSucc ≤ s+N+L.boundary l.succ by omega)
      (fun i h₁ h₂ => he i (by omega) (by omega))
    rw [hleft,hright,add_right_comm s (N:ℤ),add_right_comm s (N:ℤ)]
    exact (product_period_translate T hv).symm
  · subst l
    rw [tuple_active,tuple_active,← add_assoc s (N:ℤ) t,
      add_right_comm s (N:ℤ) (L.boundary (L.index p).castSucc)]
    have h₀ := hb (L.index p).castSucc
    have hh := fixed_suffix T (f := f) hper (s+L.boundary (L.index p).castSucc)
      (s+N+t+L.boundary (L.index p).succ) q (by omega) (fun i h₁ h₂ => he i (by omega) (by omega))
    rwa [← hN] at hh
  · rw [tuple_after _ _ _ _ _ h,tuple_after _ _ _ _ _ h,← add_assoc s (N:ℤ) t]

variable (pure : ℤ → Bool)

noncomputable def chain (s : ℤ) : ℕ → Option (Record P M g)
  | 0 => none
  | n+1 =>
    let t := s + (n : ℤ)*N
    advance T f L.boundary t (t+N) (feasible f L t 1) (pure t) (chain s n)

theorem chain_open (s : ℤ) (n : ℕ) (hn : 0 < n) (h : pure s = false)
    (p : P) (hp : p ∈ feasible f L s n) :
    chain T f L pure s n = some
      (atBoundary T f L.boundary s (s+(n:ℤ)*N) (feasible f L s n)) := by
  induction n with
  | zero => omega
  | succ i ih =>
    rw [chain]
    by_cases hi : i = 0
    · subst i
      have hne : (feasible f L s 1).Nonempty := ⟨p,hp⟩
      simp [chain,advance,h,retain,atBoundary,hne]
    have hm := (feasible_succ f L s i).le hp
    have hi₀ : 0 < i := Nat.pos_of_ne_zero hi
    rw [ih hi₀ hm.1,advance,intersect_boundary]
    · rw [← feasible_succ]
      have hne : (feasible f L s (i+1)).Nonempty := ⟨p,hp⟩
      simp [retain,atBoundary,hne,add_mul,add_assoc]
    · intro j
      have hN : (N:ℤ) ≤ (i:ℤ)*N := by exact_mod_cast Nat.le_mul_of_pos_left _ hi₀
      exact add_le_add_right (((L.sorted (Fin.le_last j.castSucc)).trans L.short).trans hN) _
    · omega

theorem chain_skip {s : ℤ} (h : pure s = true) (n : ℕ) :
    chain T f L pure s (n+1) = chain T f L pure (s+N) n := by
  induction n with
  | zero => simp [chain,advance,h]
  | succ n ih =>
    rw [chain,ih]
    conv_rhs => rw [chain]
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc,
      add_right_comm s ((n:ℤ)*N) (N:ℤ)]

/-- An actual path crossing the blocks may use any feasible position. -/
theorem chain_effective (hpur : ∀ s p, pure s = true → p ∈ feasible f L s 1 →
    SmallPeriodic d f s (s + N + L.position p))
    (s : ℤ) (n : ℕ) (p : P) (hp : p ∈ feasible f L s n) :
    effective T f L (s+(n:ℤ)*N) (chain T f L pure s n) =
    extendedTuple T f L.boundary s ((n:ℤ)*N) (L.index p) := by
  induction n generalizing s with
  | zero => simpa [chain] using effective_empty T f L s (L.index p)
  | succ n ih =>
    cases he : pure s with
    | false =>
      rw [chain_open T f L pure _ _ (Nat.succ_pos _) he p hp]
      exact effective_unique T f L s _ (Nat.succ_pos _) p hp
    | true =>
      have hh : p ∈ feasible f L s 1 := fun k => hp ⟨k.val,by omega⟩
      have ht : p ∈ feasible f L (s+N) n := by
        intro k
        have h := hp k.succ
        simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at h ⊢
        convert h using 1 <;> ring
      rw [chain_skip T f L pure he,Nat.cast_succ,add_mul,one_mul,add_comm _ (N:ℤ),
        ← add_assoc,ih _ ht,omit_pure T f L (by positivity) p (hpur s p he hh)]

end StarHeight.Record
