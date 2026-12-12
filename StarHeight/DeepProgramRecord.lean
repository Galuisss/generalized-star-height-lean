module

public import StarHeight.DeepRecord
public import StarHeight.DeepGridTrajectory

@[expose] public section

namespace StarHeight.EarlyPlan.Program

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers EpisodeTuple
open DeepCross DeepTracking DeepStop
open EpisodeEndpoint EpisodeTerminal
open scoped Classical

variable {α W M : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N : ℕ}
variable (P : Program α W M g K r d N)

noncomputable def deepSlots (f v : ℤ → α) (s k : ℤ) : Set (Slot M g K r) :=
  if ShortPeriod d v then {i | AgreesOn f v (s + P.layout.position i) k} else ∅

noncomputable def deepRecord (f v : ℤ → α) (s k : ℤ) (mem : Memory M g K r) :
    Memory M g K r :=
  Record.advance P.T f P.layout.boundary s k (P.deepSlots f v s k)
    (decide (SmallPeriodic d f s k)) mem

def nextSlots (f v : ℤ → α) (b : ℤ) : Set (Slot M g K r) :=
  {i | AgreesOn f v b (b + P.layout.position i)}

theorem layout_pos_nonneg (i : Slot M g K r) : 0 ≤ P.layout.position i := by
  have h := P.layout.interior i
  have hl := P.layout.sorted (Fin.zero_le (P.layout.index i).castSucc)
  rw [P.layout.start] at hl
  unfold Interior at h
  have h₁ : 0 ≤ 2 * (d : ℤ)^2 + 2 * Fintype.card M * (d:ℤ) := by positivity
  omega

theorem layout_pos_le (i : Slot M g K r) : P.layout.position i ≤ P.I := by
  have h := P.layout.interior i
  have hr := P.layout.sorted (Fin.le_last (P.layout.index i).succ)
  unfold Interior at h
  have h₁ : 0 ≤ 2 * (d : ℤ)^2 + 2 * Fintype.card M * (d:ℤ) := by positivity
  exact (show P.layout.position i ≤ P.layout.boundary (P.layout.index i).succ by omega).trans hr

private theorem period_mono {v : ℤ → α} {d d' : ℕ} (hd : d ≤ d') :
    ShortPeriod d v → ShortPeriod d' v := by
  rintro ⟨p, hp, hp', hPer⟩
  exact ⟨p, hp, hp'.trans_le hd, hPer⟩

/-- If a long central interval follows the deep template, an early slot is
feasible precisely when it follows that same template on the two ends. -/
theorem feasible_at_deep_cut {f v : ℤ → α} {s k : ℤ} {d' : ℕ}
    (hd : d ≤ d') (hv : ShortPeriod d' v) (hk : s + P.I ≤ k)
    (hSpan : (d' : ℤ)^2 ≤ s + N - k) (hPure : AgreesOn f v k (s + N)) :
    Record.feasible f P.layout s 1 = P.deepSlots f v s k ∩ P.nextSlots f v (s + N) := by
  ext i
  have hpL := P.layout_pos_nonneg i
  have hpU := P.layout_pos_le i
  have hPos : k ≤ s + N := by have := sq_nonneg (d' : ℤ); omega
  simp only [Record.feasible, Set.mem_ofPred_eq, Fin.forall_fin_one, Fin.val_zero, Nat.cast_zero,
    zero_mul, add_zero, Nat.zero_add, Nat.cast_one, one_mul, Set.mem_inter_iff]
  constructor
  · rintro ⟨u, p, hp, hpd, hPer, hAg⟩
    have hSmall : ShortPeriod d u := ⟨p, hp, hpd, hPer⟩
    have hEq : u = v := by
      apply short_agreement (k := k) (period_mono hd hSmall) hv (r := d'^2) le_rfl
      intro x hx hx'
      push_cast at hx'
      exact (hAg x (by omega) (by omega)).symm.trans (hPure x hx (by omega))
    subst u
    refine ⟨?_, ?_⟩
    · rw [deepSlots, ite_eq_left hSmall]
      exact fun x hx hx' => hAg x hx (by omega)
    · exact fun x hx hx' => hAg x (by omega) (by omega)
  · intro h
    have hSmall : ShortPeriod d v := by
      by_contra hs
      have hm := h.1
      simp only [deepSlots, ite_eq_right hs, Set.mem_empty_iff_false] at hm
    have hLeft : AgreesOn f v (s + P.layout.position i) k := by
      simpa only [deepSlots, ite_eq_left hSmall, Set.mem_ofPred_eq] using h.1
    obtain ⟨p, hp, hpd, hPer⟩ := hSmall
    refine ⟨v, p, hp, hpd, hPer, ?_⟩
    intro x hx hx'
    by_cases hl : x < k
    · exact hLeft x hx hl
    by_cases hr : x < s + N
    · exact hPure x (le_of_not_gt hl) hr
    exact h.2 x (le_of_not_gt hr) (by omega)

theorem allPure_of_deep_cut {f v : ℤ → α} {s l k : ℤ} {d' : ℕ}
    (hd : d ≤ d') (hv : ShortPeriod d' v) (hsl : s ≤ l)
    (hLong : (d' : ℤ)^2 ≤ k - l) (hNK : k ≤ s + N)
    (hBefore : AgreesOn f v l k) (hPure : AgreesOn f v k (s + N)) :
    Record.allPure d N f s = decide (SmallPeriodic d f s k) := by
  unfold Record.allPure
  congr 1
  apply propext
  constructor
  · rintro ⟨u, p, hp, hpd, hPer, hAg⟩
    exact ⟨u, p, hp, hpd, hPer, fun x hx hx' => hAg x hx (hx'.trans_le hNK)⟩
  · rintro ⟨u, p, hp, hpd, hPer, hAg⟩
    have hu : ShortPeriod d u := ⟨p, hp, hpd, hPer⟩
    have hEq : u = v := by
      apply short_agreement (k := l) (period_mono hd hu) hv (r := d'^2) le_rfl
      intro x hx hx'
      push_cast at hx'
      exact (hAg x (hsl.trans hx) (by omega)).symm.trans (hBefore x hx (by omega))
    subst u
    exact ⟨v, p, hp, hpd, hPer, fun x hx hx' => by
      by_cases h : x < k
      · exact hAg x hx h
      · exact hPure x (le_of_not_gt h) hx'⟩


private theorem record_nonempty {f : ℤ → α} {a : ℤ}
    (ha : P.run.Reach f a) (mem : Record (Slot M g K r) M g)
    (eq : P.run.record f a = some mem) : mem.slots.Nonempty := by
  have retained (r₀ : Record (Slot M g K r) M g) (h : r₀.retain = some mem) : mem.slots.Nonempty := by
    unfold Record.retain at h
    split at h
    · rename_i hSlots
      cases h
      exact hSlots
    · cases h
  cases ha with
  | start =>
    rw [Run.record_start] at eq
    cases eq
  | step hs _ _ =>
    have hr := P.run.record_step f hs
    rw [Run.next, eq] at hr
    have he := hr.symm
    dsimp only [Program.run, Record.join, Record.advance] at he
    split at he
    · split at he
      · cases he
      · exact retained _ he
    · exact retained _ he

theorem pure_record_through {f : ℤ → α} {a : ℤ} (n : ℕ)
    (hReach : ∀ i : ℕ, i ≤ n → P.run.Reach f (a + (i : ℤ)*N))
    (hNext : ∀ i : ℕ, i < n → let t := a + (i : ℤ)*N; P.run.next f t = t+N)
    (hPure : ∀ i : ℕ, i < n → Record.allPure d N f (a + (i : ℤ)*N) = true)
    (hSlots : ∀ i : ℕ, i < n → Record.feasible f P.layout (a + (i : ℤ)*N) 1 = Set.univ) :
    P.run.record f (a + (n : ℤ)*N) =
      Record.pass Set.univ (product P.T f a (a + (n : ℤ)*N)) (P.run.record f a) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero, WordIntervals.product_self]
    apply Eq.symm
    have hA : P.run.Reach f a := by simpa only [Nat.cast_zero, zero_mul, add_zero] using hReach 0 le_rfl
    exact Record.pass_univ_one _ (P.record_nonempty hA)
  | succ n ih =>
    let t := a + (n : ℤ) * N
    have hn : n < n + 1 := Nat.lt_succ_self _
    have hne : a + ((n+1 : ℕ) : ℤ) * N = t + N := by push_cast; dsimp only [t]; ring
    have h₀ := ih (fun i h => hReach i (by omega)) (fun i h => hNext i (by omega))
      (fun i h => hPure i (by omega)) (fun i h => hSlots i (by omega))
    have h₁ := P.run.record_step f (hReach n (Nat.le_succ n))
    change P.run.record f (P.run.next f t) = Record.join P.T f P.layout t (P.run.record f t) at h₁
    rw [hNext n hn] at h₁
    rw [hne, h₁]
    unfold Record.join
    rw [hPure n hn, hSlots n hn, Record.pass_eq_advance]
    rw [h₀, Record.pass_pass, Set.inter_self, ← product_append P.T f]
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_right (by positivity)

/-- The provisional record has the same running products at the receiver
cut as at the sending cut after complete periodic padding blocks. -/
theorem deep_record_insert {f v : ℤ → α} {s k : ℤ} (j : ℕ) {p : ℕ}
    (hp : 0 < p) (hp' : p < d) (hPer : Function.Periodic v (p : ℤ))
    (hMargin : s + P.I ≤ k - Fintype.card M * (p : ℤ)) (hI : 0 ≤ P.I)
    (hPure : AgreesOn f v (k - Fintype.card M * (p : ℤ)) (k + (j * N : ℕ)))
    (mem : Memory M g K r) :
    P.deepRecord f v s k mem =
      Record.advance P.T f P.layout.boundary s (k + (j * N : ℕ)) (P.deepSlots f v s k)
        (decide (SmallPeriodic d f s k)) mem := by
  let cut := k + (j * N : ℕ)
  have hN := P.layout.divisibility p hp hp'
  have hWhole : product P.T f s cut = product P.T f s k :=
    DeepProducts.absorb_blocks P.T hPer hN j (by omega) hPure
  have hEarly (i : Fin g) :
      product P.T f (s + P.layout.boundary i.castSucc) cut =
        product P.T f (s + P.layout.boundary i.castSucc) k := by
    have hle := P.layout.sorted (Fin.le_last i.castSucc)
    change P.layout.boundary i.castSucc ≤ P.I at hle
    exact DeepProducts.absorb_blocks P.T hPer hN j (by omega) hPure
  have hEq (S : Set (Slot M g K r)) :
      Record.atBoundary P.T f P.layout.boundary s cut S =
        Record.atBoundary P.T f P.layout.boundary s k S := by
    unfold Record.atBoundary
    rw [funext hEarly]
  unfold deepRecord
  change Record.advance P.T f P.layout.boundary s k _ _ mem =
    Record.advance P.T f P.layout.boundary s cut _ _ mem
  cases mem with
  | none => simp only [Record.advance, hEq]
  | some mem => simp only [Record.advance, hWhole]

/-- Across full restarts, every intermediate pure block only extends the
running products. The record is opened at the initial bridge and filtered
once more using the prefix following the final boundary. -/
theorem deep_record_at_grid {f : ℤ → α} {s : ℤ} (j : ℕ)
    (S₀ S₁ : Set (Slot M g K r))
    (hReach : ∀ i : ℕ, i ≤ j → P.run.Reach f (s + (i : ℤ)*N))
    (hNext : ∀ i : ℕ, i ≤ j → let t := s + (i : ℤ)*N; P.run.next f t = t+N)
    (hFirst : Record.feasible f P.layout s 1 = if j = 0 then S₀ ∩ S₁ else S₀)
    (hMiddle : ∀ i : ℕ, 0 < i → i < j → Record.feasible f P.layout (s + (i : ℤ)*N) 1 = Set.univ)
    (hFinal : 0 < j → Record.feasible f P.layout (s + (j : ℤ)*N) 1 = S₁)
    (hPure : ∀ i : ℕ, 0 < i → i ≤ j → Record.allPure d N f (s + (i : ℤ)*N) = true) :
    let b := s + ((j + 1 : ℕ) : ℤ)*N
    P.run.record f b = Record.advance P.T f P.layout.boundary s b
      (S₀ ∩ S₁) (Record.allPure d N f s) (P.run.record f s) := by
  have hs : P.run.Reach f s := by simpa only [Nat.cast_zero, zero_mul, add_zero] using hReach 0 (Nat.zero_le _)
  have hn : P.run.next f s = s + N := by simpa only [Nat.cast_zero, zero_mul, add_zero] using hNext 0 (Nat.zero_le _)
  have hR := P.run.record_step f hs
  rw [hn] at hR
  change P.run.record f (s + N) = Record.join P.T f P.layout s (P.run.record f s) at hR
  cases j with
  | zero =>
    rw [ite_eq_left rfl] at hFirst
    simpa only [Nat.zero_add, Nat.cast_one, one_mul, Record.join, hFirst] using hR
  | succ j =>
    let a := s + N
    let t := s + ((j + 1 : ℕ) : ℤ) * N
    let b := s + ((j + 1 + 1 : ℕ) : ℤ) * N
    have ht (i : ℕ) : a + (i : ℤ)*N = s + ((i+1 : ℕ) : ℤ)*N := by dsimp only [a]; push_cast; ring
    have hB : t + N = b := by dsimp only [t,b]; push_cast; ring
    have hM := P.pure_record_through (a := a) j
      (by intro i hi; rw [ht]; exact hReach (i+1) (by omega))
      (by intro i hi; dsimp only; rw [ht]; exact hNext (i+1) (by omega))
      (by intro i hi; rw [ht]; exact hPure (i+1) (by omega) (by omega))
      (by intro i hi; rw [ht]; exact hMiddle (i+1) (by omega) (by omega))
    have hFinalStep := P.run.record_step f (hReach (j+1) le_rfl)
    change P.run.record f (P.run.next f t) = Record.join P.T f P.layout t (P.run.record f t)
      at hFinalStep
    rw [hNext (j+1) le_rfl, hB] at hFinalStep
    change P.run.record f b = _
    rw [hFinalStep]
    unfold Record.join
    rw [hPure (j+1) (by omega) le_rfl, hFinal (by omega), Record.pass_eq_advance]
    rw [ht j] at hM
    change P.run.record f t = _ at hM
    rw [hM, Record.pass_pass, Set.univ_inter]
    change Record.pass S₁ (product P.T f a t * product P.T f t (t+N)) (P.run.record f a) =
      Record.advance P.T f P.layout.boundary s b (S₀ ∩ S₁) (Record.allPure d N f s) (P.run.record f s)
    rw [← hB, ← product_append P.T f]
    · rw [hR]
      unfold Record.join
      simp only [Nat.succ_ne_zero, ite_false] at hFirst
      rw [hFirst]
      apply Record.pass_advance P.T f P.layout.boundary _ _ _ _
      · exact le_add_of_nonneg_right (by positivity)
      · have he : a + (j : ℤ)*N = t := ht j
        have h₀ : 0 ≤ (j : ℤ) * N := by positivity
        show a ≤ t + N
        omega
      · intro i
        have hI := (P.layout.sorted (Fin.le_last i.castSucc)).trans P.layout.short
        omega
    · have he : a + (j : ℤ)*N = t := ht j
      exact he ▸ le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_right (by positivity)

theorem deep_record_read {f v : ℤ → α} {s k : ℤ} (j : ℕ) {p : ℕ}
    (hp : 0 < p) (hp' : p < d) (hPer : Function.Periodic v (p : ℤ))
    (hI : 0 ≤ P.I) (hMargin : s + P.I ≤ k - Fintype.card M * (p : ℤ))
    (hPure : AgreesOn f v (k - Fintype.card M * (p : ℤ)) (k + (j * N : ℕ)))
    (hCut : k ≤ s+N) :
    let u := k + (j*N : ℕ)
    let b := s + ((j+1 : ℕ) : ℤ)*N
    ∀ (S₁ : Set (Slot M g K r)),
      Record.pass S₁ (product P.T f u b) (P.deepRecord f v s k (P.run.record f s)) =
        Record.advance P.T f P.layout.boundary s b (P.deepSlots f v s k ∩ S₁)
          (decide (SmallPeriodic d f s k)) (P.run.record f s) := by
  intro u b S₁
  rw [P.deep_record_insert j hp hp' hPer hMargin hI hPure]
  have hM : 0 ≤ (Fintype.card M : ℤ) * p := by positivity
  have hU : 0 ≤ ((j*N : ℕ) : ℤ) := by positivity
  apply Record.pass_advance
  · dsimp only [u]; omega
  · dsimp only [u,b]; push_cast
    rw [add_mul, one_mul]
    omega
  · intro i
    have h₀ := P.layout.sorted (Fin.le_last i.castSucc)
    change P.layout.boundary i.castSucc ≤ P.I at h₀
    dsimp only [u]
    omega

theorem feasible_subset_deepSlots {f v : ℤ → α} {s k : ℤ} {d' : ℕ}
    (hd : d ≤ d') (hv : ShortPeriod d' v) (hk : s + P.I ≤ k)
    (hSpan : (d' : ℤ)^2 ≤ s + N - k)
    (hPure : AgreesOn f v k (k + (d' : ℤ)^2)) :
    Record.feasible f P.layout s 1 ⊆ P.deepSlots f v s k := by
  intro i hf
  have hL := P.layout_pos_nonneg i
  have hU := P.layout_pos_le i
  have he := hf 0
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, Nat.zero_add, Nat.cast_one, one_mul] at he
  obtain ⟨u,p,hp,hpd,hPer,hu⟩ := he
  have hSmall : ShortPeriod d u := ⟨p,hp,hpd,hPer⟩
  have hEq : u = v := by
    apply short_agreement (k := k) (period_mono hd hSmall) hv (r := d'^2) le_rfl
    intro x hx hx'
    push_cast at hx'
    exact (hu x (by omega) (by omega)).symm.trans (hPure x hx hx')
  subst u
  rw [deepSlots, ite_eq_left hSmall]
  intro x hx hx'
  have hN := sq_nonneg (d' : ℤ)
  exact hu x hx (by omega)

theorem record_empty_of_no_deepSlot {f v : ℤ → α} {s k : ℤ} {d' : ℕ}
    (hs : P.run.Reach f s)
    (hd : d ≤ d') (hv : ShortPeriod d' v) (hk : s + P.I ≤ k)
    (hSpan : (d' : ℤ)^2 ≤ s + N - k) (hPure : AgreesOn f v k (k + (d' : ℤ)^2))
    (hNone : P.deepSlots f v s k = ∅) :
    P.run.record f (P.run.next f s) = none := by
  have he := P.feasible_subset_deepSlots hd hv hk hSpan hPure
  rw [hNone, Set.subset_empty_iff] at he
  rw [P.run.record_step f hs]
  exact Record.join_empty P.T f P.layout he _

theorem pure_record_slots {f v : ℤ → α} {s : ℤ} (hv : ShortPeriod d v)
    (hPure : AgreesOn f v s (s + N + P.I)) :
    Record.feasible f P.layout s 1 = Set.univ ∧ Record.allPure d N f s = true := by
  obtain ⟨p,hp,hpd,hPer⟩ := hv
  have hI : 0 ≤ P.I := P.layout.start ▸ P.layout.sorted (Fin.zero_le (Fin.last g))
  refine ⟨Set.eq_univ_of_forall (fun i k => ?_), ?_⟩
  · have hL := P.layout_pos_nonneg i
    have hU := P.layout_pos_le i
    change SmallPeriodic d f (s + P.layout.position i + (k.val : ℤ)*N)
      (s + P.layout.position i + (k.val + 1 : ℕ)*N)
    have hk : k.val = 0 := by omega
    simp only [hk, Nat.cast_zero, zero_mul, add_zero, Nat.zero_add, Nat.cast_one, one_mul]
    exact ⟨v,p,hp,hpd,hPer, fun x hx hx' => hPure x (by omega) (by omega)⟩
  · exact decide_eq_true ⟨v,p,hp,hpd,hPer, fun x hx hx' => hPure x hx (by omega)⟩

theorem pure_record_final {f v : ℤ → α} {s : ℤ} {d' : ℕ}
    (hd : d ≤ d') (hv : ShortPeriod d v) (hLen : (d' : ℤ)^2 ≤ N - P.I)
    (hPure : AgreesOn f v s (s + N)) :
    Record.feasible f P.layout s 1 = P.nextSlots f v (s + N) ∧
      Record.allPure d N f s = true := by
  have hI : 0 ≤ P.I := P.layout.start ▸ P.layout.sorted (Fin.zero_le (Fin.last g))
  have he := P.feasible_at_deep_cut hd (period_mono hd hv) (k := s + P.I) le_rfl
    (by omega) (fun x hx hx' => hPure x (by omega) hx')
  have hf : P.deepSlots f v s (s + P.I) = Set.univ := by
    rw [deepSlots, ite_eq_left hv]
    exact Set.eq_univ_of_forall (fun i x hx hx' => hPure x
      (by have := P.layout_pos_nonneg i; omega)
      (by have := P.layout.short; change P.I ≤ N at this; omega))
  rw [hf, Set.univ_inter] at he
  refine ⟨he, decide_eq_true ?_⟩
  obtain ⟨p,hp,hpd,hPer⟩ := hv
  exact ⟨v,p,hp,hpd,hPer,hPure⟩

/-- When a small template sends from its standard base, the deep record
obtained at a short overrun equals the actual record at that boundary. -/
theorem deep_record_next_small {f v : ℤ → α} {s l k : ℤ} {d' : ℕ}
    (j : ℕ) (hd : d ≤ d') (hSmall : ShortPeriod d v)
    (hReach : ∀ i : ℕ, i ≤ j → P.run.Reach f (s + (i : ℤ)*N))
    (hNext : ∀ i : ℕ, i ≤ j → let t := s + (i : ℤ)*N; P.run.next f t = t+N)
    (hsl : s ≤ l) (hLeft : (d' : ℤ)^2 ≤ k-l) (hRight : (d' : ℤ)^2 ≤ s+N-k)
    (hWindow : (d' : ℤ)^2 ≤ N-P.I)
    (hMargin : l ≤ k - Fintype.card M * (d : ℤ) ∧ s + P.I ≤ k - Fintype.card M * (d : ℤ))
    (hAgree : AgreesOn f v l (s+((j+1 : ℕ) : ℤ)*N)) :
    let b := s + ((j + 1 : ℕ) : ℤ)*N
    let cut := k + (j*N : ℕ)
    P.run.record f b = Record.pass (P.nextSlots f v b) (product P.T f cut b)
      (P.deepRecord f v s k (P.run.record f s)) := by
  let b := s + ((j + 1 : ℕ) : ℤ)*N
  have hI : 0 ≤ P.I := P.layout.start ▸ P.layout.sorted (Fin.zero_le (Fin.last g))
  have hI' : P.I ≤ N := P.layout.short
  have hNK : k ≤ s + N := by have := sq_nonneg (d' : ℤ); omega
  have hlk : l ≤ k := by have := sq_nonneg (d' : ℤ); omega
  have hsN : s + N ≤ b := by
    have h := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ (j + 1 : ℕ) by omega)
      (show (0 : ℤ) ≤ N by positivity)
    simpa only [b, one_mul] using add_le_add_right h s
  have hsI : s + P.I ≤ k := by
    have hn : 0 ≤ (Fintype.card M : ℤ)*d := by positivity
    omega
  have hHere : AgreesOn f v k (s+N) := fun x hx hx' => hAgree x (hlk.trans hx) (hx'.trans_le hsN)
  have hSmall' := period_mono hd hSmall
  have hStartSlots := P.feasible_at_deep_cut hd hSmall' hsI hRight hHere
  have hFirst : Record.feasible f P.layout s 1 =
      if j=0 then P.deepSlots f v s k ∩ P.nextSlots f v b else P.deepSlots f v s k := by
    rw [hStartSlots]
    by_cases hj : j=0
    · simp only [ite_eq_left hj]
      have hb : b = s+N := by simp [b,hj]
      rw [hb]
    · rw [ite_eq_right hj]
      have hB : s + N + P.I ≤ b := by
        have h := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ (j+1 : ℕ) by omega)
          (show (0 : ℤ) ≤ N by positivity)
        dsimp only [b]
        omega
      have hU : P.nextSlots f v (s+N) = Set.univ := by
        exact Set.eq_univ_of_forall (fun i x hx hx' => hAgree x (by omega)
          (by have := P.layout_pos_le i; omega))
      rw [hU, Set.inter_univ]
  have hMid (i : ℕ) (hi : 0 < i) (he : i < j) :
      Record.feasible f P.layout (s + (i : ℤ)*N) 1 = Set.univ := by
    have hL : l ≤ s + (i : ℤ)*N := by
      have h := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ i by omega) (show (0 : ℤ) ≤ N by positivity)
      rw [one_mul] at h
      omega
    have hR : s+(i : ℤ)*N+N+P.I ≤ b := by
      have h := mul_le_mul_of_nonneg_right (show (i : ℤ)+2 ≤ (j+1 : ℕ) by omega)
        (show (0 : ℤ) ≤ N by positivity)
      rw [add_mul, two_mul] at h
      dsimp only [b]
      omega
    exact (P.pure_record_slots hSmall (fun x hx hx' => hAgree x (hL.trans hx) (hx'.trans_le hR))).1
  have hFinal (i : ℕ) (hi : 0 < i) (hij : i ≤ j) :
      Record.feasible f P.layout (s + (i : ℤ)*N) 1 = P.nextSlots f v (s + (i : ℤ)*N+N) ∧
        Record.allPure d N f (s + (i : ℤ)*N) = true := by
    have hL : l ≤ s + (i : ℤ)*N := by
      have h := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ i by omega) (show (0 : ℤ) ≤ N by positivity)
      rw [one_mul] at h
      omega
    have hR : s+(i : ℤ)*N+N ≤ b := by
      have h := mul_le_mul_of_nonneg_right (show (i : ℤ)+1 ≤ (j+1 : ℕ) by omega)
        (show (0 : ℤ) ≤ N by positivity)
      rw [add_mul, one_mul] at h
      dsimp only [b]
      omega
    exact P.pure_record_final hd hSmall hWindow (fun x hx hx' => hAgree x (hL.trans hx) (hx'.trans_le hR))
  have hB : s+(j : ℤ)*N+N = b := by dsimp only [b]; push_cast; ring
  have hCanonical := P.deep_record_at_grid j _ _ hReach hNext hFirst hMid
    (fun hj => hB ▸ (hFinal j hj le_rfl).1) (fun i hi hj => (hFinal i hi hj).2)
  obtain ⟨p,hp,hpd,hPer⟩ := hSmall
  have hP : (Fintype.card M : ℤ)*p ≤ (Fintype.card M : ℤ)*d :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have hkB : k + ((j*N : ℕ) : ℤ) ≤ b := by
    rw [← hB]
    push_cast
    omega
  have hRecv := P.deep_record_read j hp hpd hPer hI (by omega)
    (fun x hx hx' => hAgree x (by omega) (hx'.trans_le hkB)) hNK (P.nextSlots f v b)
  have hAll : Record.allPure d N f s = decide (SmallPeriodic d f s k) :=
    allPure_of_deep_cut hd hSmall' hsl hLeft hNK
      (fun x hx hx' => hAgree x hx (by omega)) hHere
  dsimp only [b] at hRecv hCanonical ⊢
  rw [hCanonical, hAll, hRecv]

theorem bridge_of_feasible {f : ℤ → α} {s : ℤ}
    (i : Slot M g K r) (hi : i ∈ Record.feasible f P.layout s 1)
    (hCenter : s + P.layout.position i ≤ P.E.center s)
    (hStd : ∀ v, ShortPeriod d v → AgreesOn f v (s + P.layout.position i) (s+N) →
      StandardHead P.E f v s) : P.bridge f s := by
  have h := hi 0
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, Nat.zero_add, Nat.cast_one, one_mul] at h
  obtain ⟨v,p,hp,hpd,hPer,hAgree⟩ := h
  have hPos := P.layout_pos_nonneg i
  have hBody : AgreesOn f v (s + P.layout.position i) (s+N) :=
    fun x hx hx' => hAgree x hx (by omega)
  have hReady := hStd v ⟨p,hp,hpd,hPer⟩ hBody
  have hWidth := (show P.E.Bounds from P.geometry.bounds).width_pos _
  have hLen : P.E.scale.restartLength = N := P.length
  have hPure : AgreesOn f v (P.E.center s) (s+P.E.scale.stop) := by
    intro x hx hx'
    exact hBody x (hCenter.trans hx) (by unfold Scale.stop at hx'; omega)
  obtain ⟨hRestart, _, hEnd⟩ := hReady.full_restart hPure
  refine ⟨hRestart, by rwa [hLen] at hEnd, P.S.position i, P.S.mem i, ?_⟩
  rw [← P.placed i]
  exact ⟨v,p,hp,hpd,hPer,hBody⟩

theorem record_empty_of_not_bridge {f : ℤ → α} {s : ℤ}
    (hs : P.run.Reach f s) (hNo : ¬P.bridge f s)
    (hCenter : ∀ i, s + P.layout.position i ≤ P.E.center s)
    (hStd : ∀ i v, ShortPeriod d v → AgreesOn f v (s + P.layout.position i) (s+N) →
      StandardHead P.E f v s) :
    P.run.record f (P.run.next f s) = none := by
  have hEmpty : Record.feasible f P.layout s 1 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    exact fun i hi => hNo (P.bridge_of_feasible i hi (hCenter i) (hStd i))
  rw [P.run.record_step f hs]
  exact Record.join_empty P.T f P.layout hEmpty _

theorem no_bridge_of_long_disagreement {f v : ℤ → α} {s l q : ℤ} {d' : ℕ}
    (hd : d ≤ d') (hv : ShortPeriod d' v)
    (hL : ∀ i, s + P.layout.position i ≤ l)
    (hq : f q ≠ v q) (hEnd : q < P.run.next f s)
    (hLen : (d' : ℤ)^2 ≤ q-l) (hPure : AgreesOn f v l q) :
    ¬ P.bridge f s := by
  rintro ⟨_,hlen,p,hp,w,p₀,hp₀,hpd,hPer,hAg⟩
  have hCast : ∃ i : Slot M g K r, P.layout.position i = p := by
    obtain ⟨i,hi⟩ := Set.mem_toFinset.mp hp
    exact ⟨i, (P.placed i).trans hi⟩
  obtain ⟨i,hi⟩ := hCast
  have hpL : s+p ≤ l := hi ▸ hL i
  change q < (P.E.evaluate f s).ending at hEnd
  rw [hlen] at hEnd
  have hSmall : ShortPeriod d w := ⟨p₀,hp₀,hpd,hPer⟩
  have hEq : w = v := by
    apply short_agreement (k := l) (period_mono hd hSmall) hv (r := d'^2) le_rfl
    intro x hx hx'
    push_cast at hx'
    exact (hAg x (hpL.trans hx) (by omega)).symm.trans (hPure x hx (by omega))
  subst w
  exact hq (hAg q (by have := sq_nonneg (d' : ℤ); omega) hEnd)

/-- Continue the record across the short next-origin prefix. This intermediate
record is also used when the receiver absorbs the next episode. -/
noncomputable def recordAtOverrun (f v : ℤ → α) (cut b : ℤ) (mem : Memory M g K r) : Memory M g K r :=
  Record.pass (P.nextSlots f v b) (product P.T f cut b) mem

noncomputable def memoryAfter (f v : ℤ → α) (cut b : ℤ) (kind : Kind)
    (mem : Memory M g K r) : Memory M g K r :=
  if kind = .nextSender then P.recordAtOverrun f v cut b mem else none

theorem deepRecord_of_noSlot {f v : ℤ → α} {s k : ℤ} {mem : Memory M g K r}
    (h : P.deepSlots f v s k = ∅) : P.deepRecord f v s k mem = none := by
  unfold deepRecord
  rw [h]
  cases mem <;> simp [Record.advance, Record.retain, Record.atBoundary, Record.intersect]

theorem memoryAfter_next_small {f v : ℤ → α} {s l k : ℤ} {d' : ℕ}
    (j : ℕ) (hd : d ≤ d') (hSmall : ShortPeriod d v)
    (hReach : ∀ i : ℕ, i ≤ j → P.run.Reach f (s + (i : ℤ)*N))
    (hNext : ∀ i : ℕ, i ≤ j → let t := s + (i : ℤ)*N; P.run.next f t = t+N)
    (hsl : s ≤ l) (hLeft : (d' : ℤ)^2 ≤ k-l) (hRight : (d' : ℤ)^2 ≤ s+N-k)
    (hWindow : (d' : ℤ)^2 ≤ N-P.I)
    (hMargin : l ≤ k - Fintype.card M * (d : ℤ) ∧ s + P.I ≤ k - Fintype.card M * (d : ℤ))
    (hAgree : AgreesOn f v l (s+((j+1 : ℕ) : ℤ)*N)) :
    let b := s + ((j + 1 : ℕ) : ℤ)*N
    let cut := k + (j*N : ℕ)
    P.memoryAfter f v cut b .nextSender (P.deepRecord f v s k (P.run.record f s)) =
      P.run.record f b := by
  have h := (P.deep_record_next_small j hd hSmall hReach hNext hsl hLeft hRight hWindow hMargin hAgree).symm
  simpa only [memoryAfter, ite_true, recordAtOverrun] using h

theorem record_none_over_pure {f : ℤ → α} {s : ℤ} (j : ℕ) (hNone : P.run.record f s = none)
    (hReach : ∀ i : ℕ, i ≤ j → P.run.Reach f (s + (i : ℤ)*N))
    (hNext : ∀ i : ℕ, i < j → let t := s + (i : ℤ)*N; P.run.next f t = t+N)
    (hPure : ∀ i : ℕ, i < j → Record.allPure d N f (s + (i : ℤ)*N) = true) :
    P.run.record f (s + (j : ℤ)*N) = none := by
  induction j with
  | zero => simpa only [Nat.cast_zero,zero_mul,add_zero] using hNone
  | succ j ih =>
    let t := s + (j : ℤ)*N
    have hT : s + ((j+1 : ℕ) : ℤ)*N = t+N := by dsimp only [t]; push_cast; ring
    have hj : j < j + 1 := by omega
    have hRec := P.run.record_step f (hReach j (by omega))
    change P.run.record f (P.run.next f t) = Record.join P.T f P.layout t (P.run.record f t) at hRec
    rw [hNext j hj] at hRec
    rw [hT,hRec]
    unfold Record.join
    rw [ih (fun i hi => hReach i (by omega)) (fun i hi => hNext i (by omega)) (fun i hi => hPure i (by omega))]
    rw [hPure j hj]
    rfl

theorem memoryAfter_next_noSlot {f v : ℤ → α} {s k b cut : ℤ}
    (hNone : P.deepSlots f v s k = ∅) (hBoundary : P.run.record f b = none) :
    P.memoryAfter f v cut b .nextSender (P.deepRecord f v s k (P.run.record f s)) = P.run.record f b := by
  rw [P.deepRecord_of_noSlot hNone, hBoundary]
  rfl

theorem memoryAfter_at_disagreement {f v : ℤ → α} {cut b : ℤ} {kind : Kind}
    (hKind : kind ≠ .nextSender) (hBoundary : P.run.record f b = none)
    (mem : Memory M g K r) :
    P.memoryAfter f v cut b kind mem = P.run.record f b := by
  rw [memoryAfter, ite_eq_right hKind, hBoundary]

theorem record_empty_of_shortAbsorb {f : ℤ → α} {s : ℤ}
    (hs : P.run.Reach f s) (hS : ShortAbsorb P.E f s)
    (hCenter : ∀ i, s + P.layout.position i ≤ P.E.center s)
    (hStd : ∀ i v, ShortPeriod d v → AgreesOn f v (s + P.layout.position i) (s+N) →
      StandardHead P.E f v s) :
    P.run.record f (P.run.next f s) = none := by
  have hEmpty : Record.feasible f P.layout s 1 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro i hi
    rcases hS with hReg | ⟨_,hBad⟩
    · have he := (P.bridge_of_feasible i hi (hCenter i) (hStd i)).1
      exact Bool.false_ne_true (he.symm.trans hReg.1)
    · have he := hi 0
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, Nat.zero_add, Nat.cast_one, one_mul] at he
      obtain ⟨v,p,hp,hpd,hPer,hAg⟩ := he
      have ho := P.layout_pos_nonneg i
      exact (hStd i v ⟨p,hp,hpd,hPer⟩ (fun x hx hx' => hAg x hx (by omega))).good hBad
  rw [P.run.record_step f hs]
  exact Record.join_empty P.T f P.layout hEmpty _

/-- Copies of a message use the same feasible set and products when their
cut offsets differ by whole eventual-period multiples. -/
theorem deepRecord_copies {f v : ℤ → α} {s z k k' : ℤ} {d' p : ℕ}
    (hd : d ≤ d') (hv : ShortPeriod d' v)
    (hp : Function.Periodic v (p : ℤ))
    (hL : s ≤ z) (hWide : (d' : ℤ)^2 ≤ k-z) (hCut : k ≤ k')
    (hGap : (p * (Fintype.card M).factorial : ℕ) ∣ (k'-k).toNat)
    (hEarly : s + P.I ≤ k - Fintype.card M * (p : ℤ))
    (hHead : z ≤ k - Fintype.card M * (p : ℤ))
    (hPure : AgreesOn f v z k') (mem : Memory M g K r) :
    P.deepRecord f v s k mem = P.deepRecord f v s k' mem := by
  by_cases hSmall : ShortPeriod d v
  · have hsI : 0 ≤ P.I := P.layout.start ▸ P.layout.sorted (Fin.zero_le (Fin.last g))
    have hCard : 0 ≤ (Fintype.card M : ℤ) * p := by positivity
    have hSlots : P.deepSlots f v s k = P.deepSlots f v s k' := by
      simp only [deepSlots, ite_eq_left hSmall]
      ext i
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h x hx hx'
        by_cases he : x < k
        · exact h x hx he
        · exact hPure x (by omega) hx'
      · exact fun h x hx hx' => h x hx (hx'.trans_le hCut)
    have hAll : SmallPeriodic d f s k ↔ SmallPeriodic d f s k' := by
      constructor
      · rintro ⟨u,p₀,hp₀,hpd,hPer,hAg⟩
        have hSmall' : ShortPeriod d u := ⟨p₀,hp₀,hpd,hPer⟩
        have he : u = v := by
          apply short_agreement (k := z) (period_mono hd hSmall') hv (r := d'^2) le_rfl
          intro x hx hx'
          push_cast at hx'
          exact (hAg x (hL.trans hx) (by omega)).symm.trans (hPure x hx (by omega))
        subst u
        refine ⟨v,p₀,hp₀,hpd,hPer,fun x hx hx' => ?_⟩
        by_cases he : x < k
        · exact hAg x hx he
        · exact hPure x (by omega) hx'
      · rintro ⟨u,p₀,hp₀,hpd,hPer,hAg⟩
        exact ⟨u,p₀,hp₀,hpd,hPer,fun x hx hx' => hAg x hx (hx'.trans_le hCut)⟩
    obtain ⟨j,hj⟩ := hGap
    have hk' : k' = k + (j * (p * (Fintype.card M).factorial) : ℕ) := by
      have he := congrArg (fun n : ℕ => (n : ℤ)) hj
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr hCut), mul_comm (p * (Fintype.card M).factorial) j] at he
      omega
    have hProd {a : ℤ} (ha : a ≤ k - Fintype.card M * (p : ℤ)) :
        product P.T f a k' = product P.T f a k := by
      rw [hk']
      apply DeepProducts.absorb_blocks P.T hp (dvd_refl _) j ha
      exact fun x hx hx' => hPure x (hHead.trans hx) (by rwa [hk'])
    have hInitial : Record.atBoundary P.T f P.layout.boundary s k' (P.deepSlots f v s k') =
        Record.atBoundary P.T f P.layout.boundary s k (P.deepSlots f v s k') := by
      unfold Record.atBoundary
      have he : (fun i : Fin g => product P.T f (s+P.layout.boundary i.castSucc) k') =
          (fun i : Fin g => product P.T f (s+P.layout.boundary i.castSucc) k) := by
        funext i
        have hd := P.layout.sorted (Fin.le_last i.castSucc)
        change P.layout.boundary i.castSucc ≤ P.I at hd
        exact hProd (by omega)
      rw [he]
    unfold deepRecord
    rw [hSlots,propext hAll]
    cases mem with
    | none => simp only [Record.advance,hInitial]
    | some mem => simp only [Record.advance,hProd (by omega : s ≤ k - Fintype.card M * (p : ℤ))]
  · have hEmpty (a : ℤ) : P.deepSlots f v s a = ∅ := by simp only [deepSlots, ite_eq_right hSmall]
    rw [P.deepRecord_of_noSlot (hEmpty k), P.deepRecord_of_noSlot (hEmpty k')]
end StarHeight.EarlyPlan.Program
