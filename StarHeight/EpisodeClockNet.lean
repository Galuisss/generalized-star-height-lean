module

public import OAI.Computability.StarHeight.ClockResidues
public import Mathlib

@[expose] public section

namespace StarHeight

open Finset

section FiniteField

variable {F : Type*} [Field F]

private def affineEvalEquiv {x y : F} (h : x ≠ y) : F × F ≃ F × F where
  toFun v := (v.1 * x + v.2, v.1 * y + v.2)
  invFun v := ((v.1 - v.2) / (x - y), v.1 - (v.1 - v.2) / (x - y) * x)
  left_inv v := by
    have hd := sub_ne_zero.mpr h
    have h₁ : (v.1 * x + v.2 - (v.1 * y + v.2)) / (x - y) = v.1 := by
      apply (div_eq_iff hd).mpr
      ring
    exact Prod.ext h₁ (by dsimp only; rw [h₁]; ring)
  right_inv v := by
    have hd := sub_ne_zero.mpr h
    apply Prod.ext
    · dsimp
      ring
    · dsimp
      field_simp
      ring

variable [Fintype F] [DecidableEq F]

private def hit (t : Finset F) (v : F × F) (u : F) : ℝ :=
  if v.1 * u + v.2 ∈ t then 1 else 0

private theorem sum_hit (t : Finset F) (u : F) :
    ∑ v : F × F, hit t v u = (Fintype.card F : ℝ) * t.card := by
  rw [Fintype.sum_prod_type]
  have hs (a : F) : ∑ b : F, hit t (a, b) u = (t.card : ℝ) := by
    change ∑ b : F, (if a * u + b ∈ t then (1 : ℝ) else 0) = _
    let f : F → ℝ := fun c => if c ∈ t then 1 else 0
    change ∑ b : F, f ((Equiv.addLeft (a * u)) b) = _
    rw [Equiv.sum_comp]
    simp [f]
  simp only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem sum_hit_mul (t : Finset F) (x y : F) (h : x ≠ y) :
    ∑ v : F × F, hit t v x * hit t v y = (t.card : ℝ) ^ 2 := by
  let f : F × F → ℝ := fun w =>
    (if w.1 ∈ t then 1 else 0) * (if w.2 ∈ t then 1 else 0)
  change ∑ v : F × F, f ((affineEvalEquiv h) v) = _
  rw [Equiv.sum_comp, Fintype.sum_prod_type]
  change (∑ a : F, ∑ b : F, (if a ∈ t then (1 : ℝ) else 0) *
    (if b ∈ t then 1 else 0)) = _
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [show (∑ a : F, if a ∈ t then (1 : ℝ) else 0) = t.card by
    simp]
  ring

private theorem sum_centered_hit_mul_le (t : Finset F) (x y : F) :
    let q : ℝ := t.card / Fintype.card F
    ∑ v : F × F, (hit t v x - q) * (hit t v y - q) ≤
      if x = y then (Fintype.card F : ℝ) * t.card else 0 := by
  dsimp
  let p : ℝ := Fintype.card F
  let k : ℝ := t.card
  let q := k / p
  change ∑ v : F × F, (hit t v x - q) * (hit t v y - q) ≤ if x = y then p * k else 0
  have hp : p ≠ 0 := by positivity
  have hqp : q * p = k := div_mul_cancel₀ _ hp
  have hqp₂ : p * p * (q * q) = k * k := by
    rw [show p * p * (q * q) = (q * p) * (q * p) by ring, hqp]
  have hqpk : q * (p * k) = k * k := by rw [← mul_assoc, hqp]
  have hm (v : F × F) : (hit t v x - q) * (hit t v y - q) =
      hit t v x * hit t v y - q * hit t v x - q * hit t v y + q * q := by ring
  simp only [hm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_hit, Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
  change (∑ v : F × F, hit t v x * hit t v y) - q * (p * k) - q * (p * k) +
    q * (p * p * q) ≤ _
  rw [show q * (p * p * q) = p * p * (q * q) by ring, hqp₂, hqpk]
  by_cases h : x = y
  · subst y
    have hsq (v : F × F) : hit t v x * hit t v x = hit t v x := by
      simp only [hit]
      split <;> norm_num
    simp only [hsq, sum_hit, ↓reduceIte]
    change p * k - k * k - k * k + k * k ≤ p * k
    nlinarith [sq_nonneg k]
  · rw [sum_hit_mul _ _ _ h, ite_eq_right h]
    change k ^ 2 - k * k - k * k + k * k ≤ 0
    nlinarith

/-- A second-moment covering bound for affine evaluations over a finite field. -/
theorem exists_affine_net (s t : Finset F)
    (hlarge : (Fintype.card F : ℝ) ^ 2 < (s.card : ℝ) * (t.card : ℝ) ^ 2) :
    ∃ a : F, ∀ z : F, ∃ x ∈ s, ∃ u ∈ t, ∃ v ∈ t, a * x + u - v = z := by
  classical
  let p : ℝ := Fintype.card F
  let n : ℝ := s.card
  let k : ℝ := t.card
  let q := k / p
  let m := n * q
  have hp : 0 < p := by positivity
  have hn : 0 < n := by
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg k)
    exact (not_lt_of_ge (hh.trans (sq_nonneg p))) hlarge
  have hk : 0 < k := by
    by_contra! hk
    have h₀ : k = 0 := le_antisymm hk (by positivity)
    change p ^ 2 < n * k ^ 2 at hlarge
    simp [h₀, not_lt.mpr (sq_nonneg p)] at hlarge
  let centered (v : F × F) := ∑ x ∈ s, (hit t v x - q)
  have hsumsq : ∑ v : F × F, centered v ^ 2 ≤ n * (p * k) := by
    simp only [centered, pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ y ∈ s, ∑ x ∈ s, ∑ v : F × F, (hit t v x - q) * (hit t v y - q) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ ≤ ∑ y ∈ s, p * k := Finset.sum_le_sum fun y hy => by
        calc
          _ ≤ ∑ x ∈ s, if x = y then p * k else 0 :=
            Finset.sum_le_sum (fun x _ => sum_centered_hit_mul_le t x y)
          _ = _ := by simp [Finset.sum_ite_eq', hy]
      _ = _ := by simp [n, nsmul_eq_mul]
  let misses (a : F) := Finset.univ.filter fun b : F => ∀ x ∈ s, a * x + b ∉ t
  have hmiss (a b : F) (hab : b ∈ misses a) : centered (a, b) = -m := by
    have hz (x) (hx : x ∈ s) : hit t (a, b) x = 0 :=
      ite_eq_right ((Finset.mem_filter.mp hab).2 x hx)
    calc
      centered (a, b) = ∑ _ ∈ s, -q :=
        Finset.sum_congr rfl fun x hx => by rw [hz x hx, zero_sub]
      _ = -m := by simp [m, n, nsmul_eq_mul]
  have hfind : ∃ a : F, (misses a).card < t.card := by
    by_contra! h
    have hlo (a : F) : k * m ^ 2 ≤ ∑ b : F, centered (a, b) ^ 2 := by
      calc
        _ ≤ (misses a).card * m ^ 2 :=
          mul_le_mul_of_nonneg_right (by change (t.card : ℝ) ≤ _; exact_mod_cast h a) (sq_nonneg m)
        _ = ∑ b ∈ misses a, centered (a, b) ^ 2 := by
          rw [← nsmul_eq_mul]
          rw [← Finset.sum_const]
          exact Finset.sum_congr rfl fun b hb => by rw [hmiss a b hb, neg_sq]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun b _ _ => sq_nonneg (centered (a, b)))
    have hb := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hlo a)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hb
    rw [Fintype.sum_prod_type] at hsumsq
    change p * (k * m ^ 2) ≤ _ at hb
    have hm : m = n * k / p := by simp [m, q, mul_div_assoc]
    have h' := hb.trans hsumsq
    rw [hm] at h'
    have he : p * (k * (n * k / p) ^ 2) = n * k / p * (n * k ^ 2) := by
      field_simp
    have he' : n * (p * k) = n * k / p * p ^ 2 := by
      field_simp
    rw [he, he'] at h'
    exact (not_le_of_gt hlarge) (le_of_mul_le_mul_left h' (by positivity))
  obtain ⟨a, ha⟩ := hfind
  refine ⟨a, fun z => ?_⟩
  have hgood : ∃ v ∈ t, v - z ∉ misses a := by
    by_contra! h
    have hsub : t.image (· - z) ⊆ misses a := by
      rintro b hb
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
      exact h v hv
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (sub_left_injective)] at hcard
    exact (not_le_of_gt ha) hcard
  obtain ⟨v, hv, hv'⟩ := hgood
  have hx : ∃ x ∈ s, a * x + (v - z) ∈ t := by
    simpa [misses] using hv'
  obtain ⟨x, hx, ht⟩ := hx
  refine ⟨x, hx, v, hv, a * x + (v - z), ht, ?_⟩
  ring

end FiniteField

open OAI.GeneralizedStarHeight

/-- A set of sufficiently many integer times can trace a fixed-radius circle net. -/
theorem exists_integer_circle_net (s : Finset ℤ) (hs : 4000001 ≤ s.card) :
    ∃ speed : ℝ, 0 ≤ speed ∧ speed < 1 ∧ ∀ z : UnitAddCircle, ∃ x ∈ s, ‖z + (((x : ℝ) * speed : ℝ) : UnitAddCircle)‖ < 1 / 400 := by
  classical
  let B := ∑ x ∈ s, x.natAbs
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max 4000 (2 * B + 1))
  let : Fact p.Prime := ⟨hprime⟩
  have hp₁ : 4000 ≤ p := (le_max_left _ _).trans hp
  have hp₂ : 2 * B < p := by have := (le_max_right 4000 (2 * B + 1)).trans hp; omega
  have hp₀ : 0 < p := hprime.pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp₀
  let r := s.image (Int.cast : ℤ → ZMod p)
  have hr : r.card = s.card := by
    apply Finset.card_image_iff.mpr
    intro x hx y hy he
    have h₁ : x.natAbs ≤ B := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
    have h₂ : y.natAbs ≤ B := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hy
    have hxy := (Int.natAbs_sub_le y x).trans (Nat.add_le_add h₂ h₁)
    have hh := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).mp he
    have hz : y - x = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hh (by
      simp only [Int.natAbs_natCast]
      omega)
    exact (sub_eq_zero.mp hz).symm
  let t := (Finset.range (p / 1000)).image (Nat.cast : ℕ → ZMod p)
  have ht : t.card = p / 1000 := by
    rw [← Finset.card_range (p / 1000)]
    apply Finset.card_image_iff.mpr
    intro x hx y hy hxy
    have hx' : x < p := (Finset.mem_range.mp hx).trans_le (Nat.div_le_self _ _)
    have hy' : y < p := (Finset.mem_range.mp hy).trans_le (Nat.div_le_self _ _)
    have he := congrArg ZMod.val hxy
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] using he
  have hlarge : (Fintype.card (ZMod p) : ℝ) ^ 2 < (r.card : ℝ) * (t.card : ℝ) ^ 2 := by
    rw [ZMod.card, hr, ht]
    have hp' : p ≤ 2000 * (p / 1000) := by omega
    have hq' : 0 < p / 1000 := by omega
    have hq : (0 : ℝ) < (p / 1000 : ℕ) := by exact_mod_cast hq'
    have hp'R : (p : ℝ) ≤ 2000 * ↑(p / 1000 : ℕ) := by exact_mod_cast hp'
    have hs' : (4000000 : ℝ) < s.card := by exact_mod_cast (show 4000000 < s.card by omega)
    calc
      _ ≤ (2000 * ↑(p / 1000 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ hpR.le hp'R _
      _ = 4000000 * (↑(p / 1000 : ℕ) : ℝ) ^ 2 := by ring
      _ < _ := mul_lt_mul_of_pos_right hs' (sq_pos_of_pos hq)
  obtain ⟨a, ha⟩ := exists_affine_net r t hlarge
  have hsmall (u : ZMod p) (hu : u ∈ t) : ‖ZMod.toAddCircle u‖ ≤ 1 / 1000 := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    have hj' : j * 1000 ≤ p := by
      have := Finset.mem_range.mp hj
      omega
    have hjR : (j : ℝ) * 1000 ≤ p := by exact_mod_cast hj'
    rw [ZMod.toAddCircle_natCast]
    refine (RobustClock.norm_coe_le_abs _).trans ?_
    rw [abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ hpR).mpr
    linarith
  have hspeed (x : ℤ) :
      ZMod.toAddCircle (a * (x : ZMod p)) =
        (((x : ℝ) * ((a.val : ℝ) / p) : ℝ) : UnitAddCircle) := by
    calc
      _ = ZMod.toAddCircle (↑((a.val : ℤ) * x) : ZMod p) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
      _ = _ := by
        rw [ZMod.toAddCircle_intCast]
        push_cast
        rw [mul_comm, mul_div_assoc]
  refine ⟨(a.val : ℝ) / p, by positivity, ?_, fun z => ?_⟩
  · exact (div_lt_one hpR).mpr (by exact_mod_cast ZMod.val_lt a)
  · obtain ⟨j, hj⟩ := RobustClock.grid_near p hp₀ z
    obtain ⟨x, hx, u, hu, v, hv, he⟩ := ha (j : ℕ)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨i, hi, ?_⟩
    rw [← hspeed]
    have he' : z + ZMod.toAddCircle (a * (i : ZMod p)) =
        (z + (((j : ℝ) / p : ℝ) : UnitAddCircle)) + (ZMod.toAddCircle v - ZMod.toAddCircle u) := by
      rw [← ZMod.toAddCircle_natCast (N := p) (j : ℕ), ← he, map_sub, map_add]
      abel
    rw [he']
    refine (norm_add_le _ _).trans_lt ?_
    have hmesh : (1 : ℝ) / (2 * p) ≤ 1 / 8000 := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (p : ℝ))).mpr
      have hpR' : (4000 : ℝ) ≤ p := by exact_mod_cast hp₁
      linarith
    linarith [hj.trans hmesh, (norm_sub_le (ZMod.toAddCircle v) (ZMod.toAddCircle u)),
      hsmall u hu, hsmall v hv]

end StarHeight
