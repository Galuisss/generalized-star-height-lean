module

public import OAI.Computability.StarHeight.BoundarySnapshots
public import OAI.Computability.StarHeight.SuffixDecoder

@[expose] public section

namespace StarHeight
namespace EpisodeTuple

open OAI.GeneralizedStarHeight LocalMarkers WordIntervals

variable {Alphabet M : Type*}

def SmallPeriodic (d : ℕ) (f : ℤ → Alphabet) (a b : ℤ) : Prop :=
  ∃ (v : ℤ → Alphabet) (p : ℕ), 0 < p ∧ p < d ∧ Function.Periodic v (p : ℤ) ∧ AgreesOn f v a b

private theorem consecutive_agreement {f v : ℤ → Alphabet} {a N : ℤ} {n : ℕ}
    (h : ∀ i : Fin n, AgreesOn f v (a + (i.val : ℤ) * N) (a + (i.val + 1 : ℕ) * N)) :
    AgreesOn f v a (a + (n : ℤ) * N) := by
  induction n with
  | zero =>
    intro t hlo hhi
    simp at hhi
    omega
  | succ n ih =>
    have hfirst := ih (fun i => h i.castSucc)
    have hlast := h (Fin.last n)
    intro t hlo hhi
    by_cases ht : t < a + (n : ℤ) * N
    · exact hfirst t hlo ht
    · exact hlast t (le_of_not_gt ht) hhi

/-- Two shifted runs of small-period blocks with sufficiently long overlaps share
one continuation on their union. -/
theorem interlaced_periods {f : ℤ → Alphabet} {d n : ℕ} {a b N : ℤ}
    (hn : 0 < n) (hN : 0 < N) (hab : a ≤ b)
    (hgap : (d : ℤ) ^ 2 ≤ b - a) (hrest : (d : ℤ) ^ 2 ≤ a + N - b)
    (hA : ∀ i : Fin n, SmallPeriodic d f (a + (i.val : ℤ) * N) (a + (i.val + 1 : ℕ) * N))
    (hB : ∀ i : Fin n, SmallPeriodic d f (b + (i.val : ℤ) * N) (b + (i.val + 1 : ℕ) * N)) :
    SmallPeriodic d f a (b + (n : ℤ) * N) := by
  classical
  choose vA pA hpA₀ hpA₁ hperA hAgreeA using hA
  choose vB pB hpB₀ hpB₁ hperB hAgreeB using hB
  have hProd (i j : Fin n) : (pA i : ℤ) * pB j ≤ (d : ℤ) ^ 2 := by
    rw [pow_two]
    exact mul_le_mul (by exact_mod_cast (hpA₁ i).le) (by exact_mod_cast (hpB₁ j).le)
      (by positivity) (by positivity)
  have hsame (i : Fin n) : vA i = vB i := by
    refine periodic_agree (by exact_mod_cast hpA₀ i) (by exact_mod_cast hpB₀ i)
      (hperA i) (hperB i) (b + (i.val : ℤ) * N) ?_
    intro t hlo hhi
    have h := hProd i i
    have hstep : ((i.val + 1 : ℕ) : ℤ) * N = (i.val : ℤ) * N + N := by push_cast; ring
    have hm := hAgreeA i t (by omega) (by rw [hstep]; omega)
    have hm' := hAgreeB i t hlo (by rw [hstep]; omega)
    exact hm.symm.trans hm'
  have hnext (k : ℕ) (hk : k + 1 < n) :
      vA ⟨k + 1, hk⟩ = vB ⟨k, by omega⟩ := by
    let i : Fin n := ⟨k + 1, hk⟩
    let j : Fin n := ⟨k, by omega⟩
    refine periodic_agree (by exact_mod_cast hpA₀ i) (by exact_mod_cast hpB₀ j)
      (hperA i) (hperB j) (a + (k + 1 : ℕ) * N) ?_
    intro t hlo hhi
    have h := hProd i j
    have hstep : ((k + 1 : ℕ) : ℤ) * N = (k : ℤ) * N + N := by push_cast; ring
    have hstep' : ((k + 1 + 1 : ℕ) : ℤ) * N = ((k + 1 : ℕ) : ℤ) * N + N := by push_cast; ring
    have hm := hAgreeA i t (by exact hlo) (by
      change t < a + ((k + 1 + 1 : ℕ) : ℤ) * N
      rw [hstep']
      omega)
    have hm' := hAgreeB j t (by change b + (k : ℤ) * N ≤ t; omega) (by
      change t < b + ((k + 1 : ℕ) : ℤ) * N
      omega)
    exact hm.symm.trans hm'
  have hall (k : ℕ) (hk : k < n) : vA ⟨k, hk⟩ = vA ⟨0, hn⟩ := by
    induction k with
    | zero => rfl
    | succ k ih => exact (hnext k hk).trans ((hsame ⟨k, by omega⟩).symm.trans (ih (by omega)))
  let v := vA ⟨0, hn⟩
  have hhA : AgreesOn f v a (a + (n : ℤ) * N) := by
    apply consecutive_agreement
    intro i
    dsimp only [v]
    rw [← hall i.val i.isLt]
    exact hAgreeA i
  have hhB : AgreesOn f v b (b + (n : ℤ) * N) := by
    apply consecutive_agreement
    intro i
    dsimp only [v]
    rw [← hall i.val i.isLt, hsame i]
    exact hAgreeB i
  refine ⟨v, pA ⟨0, hn⟩, hpA₀ _, hpA₁ _, hperA _, ?_⟩
  intro t hta htb
  by_cases ht : t < a + (n : ℤ) * N
  · exact hhA t hta ht
  · have h₀ : N ≤ (n : ℤ) * N := by
      have hh : (1 : ℤ) ≤ n := by exact_mod_cast hn
      simpa using mul_le_mul_of_nonneg_right hh hN.le
    have h₁ := sq_nonneg (d : ℤ)
    exact hhB t (by omega) htb

variable [Monoid M] [Fintype M]

theorem fixed_suffix (T : FreeMonoid Alphabet →* M) {f v : ℤ → Alphabet}
    {p : ℕ} (hp : Function.Periodic v (p : ℤ)) (a b : ℤ) (q : ℕ)
    (hs : a + (q * (Fintype.card M).factorial : ℕ) * p + Fintype.card M * p ≤ b)
    (he : AgreesOn f v a (a + (q * (Fintype.card M).factorial : ℕ) * p + Fintype.card M * p)) :
    product T f a b = product T f (a + (q * (Fintype.card M).factorial : ℕ) * p) b := by
  let c := Fintype.card M
  let z := a + (q * c.factorial : ℕ) * p
  let y := z + c * p
  have haz : a ≤ z := le_add_of_nonneg_right (by positivity)
  have hzy : z ≤ y := le_add_of_nonneg_right (by positivity)
  have hleft : product T f a y = T (segment v a p) ^ (c + q * c.factorial) := by
    rw [product_congr T (haz.trans hzy) he]
    have hlen : y - a = ((c + q * c.factorial) * p : ℕ) := by dsimp [y, z]; ring
    simpa only [product, piece, hlen, Int.toNat_natCast] using PeriodicCuts.product_periods T hp a _
  have hright : product T f z y = T (segment v a p) ^ c := by
    rw [product_congr T hzy (fun i hi hi' => he i (haz.trans hi) hi')]
    have hlen : y - z = (c * p : ℕ) := by dsimp [y]; ring
    have hseg : segment v z p = segment v a p := PeriodicCuts.segment_shift_period hp a _ p
    rw [product, piece, hlen, Int.toNat_natCast,
      PeriodicCuts.product_periods T hp z c, hseg]
  change product T f a b = product T f z b
  rw [product_append T f (haz.trans hzy) hs, product_append T f hzy hs, hleft, hright]
  rw [FiniteMonoidPeriod.pow_factorial _ (le_refl _) q]


def extendedBoundary {g : ℕ} (β : Fin (g + 1) → ℤ) (s D : ℤ) (i : Fin g) (j : Fin (g + 1)) : ℤ :=
  if j.val ≤ i.val then s + β j else s + D + β j

def extendedTuple {g : ℕ} (T : FreeMonoid Alphabet →* M) (f : ℤ → Alphabet)
    (β : Fin (g + 1) → ℤ) (s D : ℤ) (i l : Fin g) : M :=
  product T f (extendedBoundary β s D i l.castSucc) (extendedBoundary β s D i l.succ)

omit [Fintype M] in
theorem tuple_before {g : ℕ} (T : FreeMonoid Alphabet →* M) (f : ℤ → Alphabet)
    (β : Fin (g + 1) → ℤ) (s D : ℤ) {i l : Fin g} (h : l < i) :
    extendedTuple T f β s D i l = product T f (s + β l.castSucc) (s + β l.succ) := by
  have h₁ : l.val ≤ i.val := h.le
  have h₂ : l.val + 1 ≤ i.val := h
  simp [extendedTuple, extendedBoundary, h₁, h₂]

omit [Fintype M] in
theorem tuple_active {g : ℕ} (T : FreeMonoid Alphabet →* M) (f : ℤ → Alphabet)
    (β : Fin (g + 1) → ℤ) (s D : ℤ) (i : Fin g) :
    extendedTuple T f β s D i i = product T f (s + β i.castSucc) (s + D + β i.succ) := by
  simp [extendedTuple, extendedBoundary]

omit [Fintype M] in
theorem tuple_after {g : ℕ} (T : FreeMonoid Alphabet →* M) (f : ℤ → Alphabet)
    (β : Fin (g + 1) → ℤ) (s D : ℤ) {i l : Fin g} (h : i < l) :
    extendedTuple T f β s D i l = product T f (s + D + β l.castSucc) (s + D + β l.succ) := by
  have h₁ : ¬ l.val ≤ i.val := not_le.mpr h
  have h₂ : ¬ l.val + 1 ≤ i.val := not_le.mpr (Nat.lt_succ_of_lt h)
  simp [extendedTuple, extendedBoundary, h₁, h₂]

omit [Fintype M] in
theorem extendedTuple_product {g : ℕ} (T : FreeMonoid Alphabet →* M) (f : ℤ → Alphabet)
    (β : Fin (g + 1) → ℤ) (hβ : Monotone β) (s D : ℤ) (hD : 0 ≤ D) (i : Fin g) :
    (List.ofFn (extendedTuple T f β s D i)).prod = product T f (s + β 0) (s + D + β (Fin.last g)) := by
  have hmon : Monotone (extendedBoundary β s D i) := by
    intro j k hjk
    have hb := hβ hjk
    unfold extendedBoundary
    split <;> split <;> omega
  have hi : ¬ g ≤ i.val := not_le.mpr i.isLt
  have hc := product_chain T f _ hmon
  change (List.ofFn (extendedTuple T f β s D i)).prod =
    product T f (extendedBoundary β s D i 0) (extendedBoundary β s D i (Fin.last g)) at hc
  rw [show extendedBoundary β s D i 0 = s + β 0 by simp [extendedBoundary],
    show extendedBoundary β s D i (Fin.last g) = s + D + β (Fin.last g) by simp [extendedBoundary, hi]] at hc
  exact hc

omit [Fintype M] in
theorem product_period_translate (T : FreeMonoid Alphabet →* M) {v : ℤ → Alphabet}
    {D a b : ℤ} (hv : Function.Periodic v D) :
    product T v (a + D) (b + D) = product T v a b := by
  simp only [product, piece, show b + D - (a + D) = b - a by ring]
  apply congrArg T
  apply List.ofFn_inj.mpr
  funext i
  simpa only [add_right_comm] using hv (a + i.val)

private theorem extendedTuple_eq_of_agreement {g : ℕ} (T : FreeMonoid Alphabet →* M)
    {f v : ℤ → Alphabet} {p q : ℕ} (hp : Function.Periodic v (p : ℤ))
    (β : Fin (g + 1) → ℤ) (hβ : Monotone β) (s : ℤ) {i j : Fin g} (hij : i < j)
    (hI : β i.castSucc + Fintype.card M * p ≤ β i.succ)
    (hJ : β j.castSucc + Fintype.card M * p ≤ β j.succ)
    (hex : AgreesOn f v (s + β i.succ - Fintype.card M * p)
      (s + (q * (Fintype.card M).factorial : ℕ) * p + β j.castSucc + Fintype.card M * p)) :
    extendedTuple T f β s ((q * (Fintype.card M).factorial : ℕ) * p) i =
      extendedTuple T f β s ((q * (Fintype.card M).factorial : ℕ) * p) j := by
  let D : ℤ := (q * (Fintype.card M).factorial : ℕ) * p
  let k : ℤ := Fintype.card M * p
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hsep : β i.succ ≤ β j.castSucc := hβ (by exact hij)
  have hper : Function.Periodic v D := hp.nat_mul _
  change AgreesOn f v (s + β i.succ - k) (s + D + β j.castSucc + k) at hex
  change extendedTuple T f β s D i = extendedTuple T f β s D j
  funext l
  rcases lt_trichotomy l i with hli | rfl | hil
  · rw [tuple_before _ _ _ _ _ hli, tuple_before _ _ _ _ _ (hli.trans hij)]
  · rw [tuple_active, tuple_before _ _ _ _ _ hij]
    have h := PeriodicCuts.fixed_prefix T hp (s + β l.castSucc) (s + β l.succ) q
      (by change s + β l.castSucc ≤ s + β l.succ - k; change _ + k ≤ _ at hI; omega)
      (fun x hx hx' => hex x hx (by change x < s + β l.succ + D at hx'; omega))
    have hcomm : s + β l.succ + D = s + D + β l.succ := by ring
    change product T f (s + β l.castSucc) (s + β l.succ + D) = _ at h
    exact hcomm ▸ h
  · rcases lt_trichotomy l j with hlj | rfl | hjl
    · rw [tuple_after _ _ _ _ _ hil, tuple_before _ _ _ _ _ hlj]
      have h₁ : β i.succ ≤ β l.castSucc := hβ (by exact hil)
      have h₂ : β l.succ ≤ β j.castSucc := hβ (by exact hlj)
      have hmono : β l.castSucc ≤ β l.succ := hβ (by change l.val ≤ l.val + 1; omega)
      have hleft := product_congr T (f := f) (g := v)
        (show s + β l.castSucc ≤ s + β l.succ by omega)
        (fun x hx hx' => hex x (by omega) (by omega))
      have hright := product_congr T (f := f) (g := v)
        (show s + D + β l.castSucc ≤ s + D + β l.succ by omega)
        (fun x hx hx' => hex x (by omega) (by omega))
      rw [hleft, hright, add_right_comm s D (β l.castSucc), add_right_comm s D (β l.succ)]
      exact product_period_translate T hper
    · rw [tuple_after _ _ _ _ _ hil, tuple_active]
      rw [add_right_comm s D (β l.castSucc)]
      symm
      apply fixed_suffix T hp (s + β l.castSucc) (s + D + β l.succ) q
      · change s + β l.castSucc + D + k ≤ s + D + β l.succ
        change _ + k ≤ _ at hJ
        omega
      · intro x hx hx'
        change x < s + β l.castSucc + D + k at hx'
        exact hex x (by omega) (by omega)
    · rw [tuple_after _ _ _ _ _ hil, tuple_after _ _ _ _ _ hjl]


def Interior {g : ℕ} (d m : ℕ) (β : Fin (g + 1) → ℤ) (i : Fin g) (a : ℤ) : Prop :=
  let edge := 2 * (d : ℤ) ^ 2 + 2 * m * d
  β i.castSucc + edge ≤ a ∧ a + edge ≤ β i.succ

/-- In the interlaced block ranges, the extended tuple does not depend on the feasible
sending position. The minimum edge length is that of the early-cut construction. -/
theorem extendedTuple_unique {g d n N : ℕ} (T : FreeMonoid Alphabet →* M)
    {f : ℤ → Alphabet} (β : Fin (g + 1) → ℤ) (hβ : Monotone β) (s : ℤ)
    (hN : 0 < N) (hdiv : ∀ p, 0 < p → p < d → p * (Fintype.card M).factorial ∣ N)
    {i j : Fin g} {a b : ℤ}
    (hi : Interior d (Fintype.card M) β i a)
    (hj : Interior d (Fintype.card M) β j b)
    (hNwidth : (d : ℤ) ^ 2 + |b - a| ≤ N)
    (hA : ∀ k : Fin n, SmallPeriodic d f (s + a + (k.val : ℤ) * N) (s + a + (k.val + 1 : ℕ) * N))
    (hB : ∀ k : Fin n, SmallPeriodic d f (s + b + (k.val : ℤ) * N) (s + b + (k.val + 1 : ℕ) * N)) :
    extendedTuple T f β s ((n : ℤ) * N) i = extendedTuple T f β s ((n : ℤ) * N) j := by
  by_cases hn : n = 0
  · subst n
    have hzero (i : Fin g) (j : Fin (g + 1)) :
        extendedBoundary β s 0 i j = s + β j := by
      unfold extendedBoundary
      split <;> simp
    simp only [Nat.cast_zero, zero_mul]
    funext l
    unfold extendedTuple
    rw [hzero, hzero, hzero, hzero]
  have hn₀ : 0 < n := Nat.pos_of_ne_zero hn
  wlog hij : i < j generalizing i j a b
  · rcases lt_trichotomy i j with hh | hh | hji
    · exact (hij hh).elim
    · rw [hh]
    · exact (this hj hi (by rwa [abs_sub_comm]) hB hA hji).symm
  let edge := 2 * (d : ℤ) ^ 2 + 2 * (Fintype.card M : ℤ) * d
  change β i.castSucc + edge ≤ a ∧ a + edge ≤ β i.succ at hi
  change β j.castSucc + edge ≤ b ∧ b + edge ≤ β j.succ at hj
  have hspacing : β i.succ ≤ β j.castSucc := hβ (by exact hij)
  have hsq := sq_nonneg (d : ℤ)
  have hedge : 2 * (d : ℤ) ^ 2 ≤ edge := by
    dsimp [edge]
    have h : 0 ≤ 2 * (Fintype.card M : ℤ) * d := by positivity
    omega
  have hab : a ≤ b := by omega
  have hgap : (d : ℤ) ^ 2 ≤ (s + b) - (s + a) := by omega
  have hrest : (d : ℤ) ^ 2 ≤ (s + a) + N - (s + b) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hNwidth
    omega
  obtain ⟨v, p, hp, hpd, hper, hagree⟩ := interlaced_periods hn₀ (by exact_mod_cast hN)
    (show s + a ≤ s + b by omega) hgap hrest hA hB
  obtain ⟨c, hc⟩ := hdiv p hp hpd
  let q := n * c
  have hshift : (n : ℤ) * N = (q * (Fintype.card M).factorial : ℕ) * (p : ℤ) := by
    rw [hc]
    dsimp [q]
    ring
  have hpd' : (p : ℤ) ≤ d := by exact_mod_cast hpd.le
  have hp₀ : 0 ≤ (Fintype.card M : ℤ) * p := by positivity
  have hpedge : (Fintype.card M : ℤ) * p ≤ edge := by
    have hp' := mul_le_mul_of_nonneg_left hpd' (show (0 : ℤ) ≤ Fintype.card M by positivity)
    dsimp [edge]
    linarith
  rw [hshift]
  apply extendedTuple_eq_of_agreement T hper β hβ s hij (by omega) (by omega)
  intro x hx hx'
  rw [← hshift] at hx'
  exact hagree x (by omega) (by omega)

end EpisodeTuple
end StarHeight
