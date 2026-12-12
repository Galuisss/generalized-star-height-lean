module

public import StarHeight.EpisodeDeep
public import Mathlib.Data.Nat.ChineseRemainder

/-! Simultaneous congruence and separation of the deep offsets. -/

@[expose] public section

open StarHeight.EpisodeDeep
open scoped BigOperators

namespace StarHeight.Params

theorem powThree_strict : StrictMono (fun i : ℕ => (3 : ℤ) ^ i) :=
  pow_right_strictMono₀ (by decide)

private theorem powThree_difference_gt {i j : ℕ} (h : j < i) :
    (3 : ℤ) ^ (i - 1) < (3 : ℤ) ^ i - (3 : ℤ) ^ j := by
  have hpow : (3 : ℤ) ^ j ≤ 3 ^ (i - 1) := powThree_strict.monotone (by omega)
  have hpos : (0 : ℤ) < 3 ^ (i - 1) := by positivity
  have e : (3 : ℤ) ^ i = 3 ^ (i - 1) * 3 := by
    conv_lhs => rw [← show i - 1 + 1 = i by omega, pow_succ]
  rw [e]
  omega

private theorem powThree_pos_difference_inj {i j k l : ℕ} (hji : j < i) (hlk : l < k)
    (e : (3 : ℤ) ^ i - 3 ^ j = 3 ^ k - 3 ^ l) : i = k ∧ j = l := by
  have hik : i = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hle : (3 : ℤ) ^ i ≤ 3 ^ (k - 1) := powThree_strict.monotone (by omega)
      have hgt := powThree_difference_gt hlk
      have hpos : (0 : ℤ) ≤ 3 ^ j := by positivity
      omega
    · have hle : (3 : ℤ) ^ k ≤ 3 ^ (i - 1) := powThree_strict.monotone (by omega)
      have hgt := powThree_difference_gt hji
      have hpos : (0 : ℤ) ≤ 3 ^ l := by positivity
      omega
  subst k
  exact ⟨rfl, powThree_strict.injective (by omega)⟩

theorem powThree_difference_inj {i j k l : ℕ} (hne : i ≠ j) (_hne' : k ≠ l)
    (e : (3 : ℤ) ^ i - 3 ^ j = 3 ^ k - 3 ^ l) : i = k ∧ j = l := by
  rcases lt_or_gt_of_ne hne with h | h
  · have he : (3 : ℤ) ^ i < 3 ^ j := powThree_strict h
    have hkl : k < l := by
      by_contra hn
      have hf : (3 : ℤ) ^ l ≤ 3 ^ k := powThree_strict.monotone (Nat.le_of_not_gt hn)
      omega
    obtain ⟨e₁, e₂⟩ := powThree_pos_difference_inj h hkl (by omega)
    exact ⟨e₂, e₁⟩
  · have he : (3 : ℤ) ^ j < 3 ^ i := powThree_strict h
    have hkl : l < k := by
      by_contra hn
      have hf : (3 : ℤ) ^ k ≤ 3 ^ l := powThree_strict.monotone (Nat.le_of_not_gt hn)
      omega
    exact powThree_pos_difference_inj h hkl e

theorem mod_near_rep {x r m : ℤ} (hm : 0 < m) :
    ∃ y, y ≡ r [ZMOD m] ∧ x ≤ y ∧ y < x + m := by
  let y := x + (r - x) % m
  have h₁ := Int.emod_nonneg (r - x) hm.ne'
  have h₂ := Int.emod_lt_of_pos (r - x) hm
  refine ⟨y, ?_, by dsimp [y]; omega, by dsimp [y]; omega⟩
  apply Int.modEq_iff_dvd.mpr
  refine ⟨(r - x) / m, ?_⟩
  have := Int.emod_add_mul_ediv (r - x) m
  dsimp [y]
  omega

theorem int_crt_three {n m l : ℕ} (hn : 0 < n) (hm : 0 < m) (hl : 0 < l)
    (hnm : n.Coprime m) (hnl : n.Coprime l) (hml : m.Coprime l)
    (x y z : ℤ) :
    ∃ r : ℤ, r ≡ x [ZMOD (n : ℤ)] ∧ r ≡ y [ZMOD (m : ℤ)] ∧ r ≡ z [ZMOD (l : ℤ)] := by
  let x' := (x % (n : ℤ)).toNat
  let y' := (y % (m : ℤ)).toNat
  let z' := (z % (l : ℤ)).toNat
  let b := Nat.chineseRemainder hnm x' y'
  let a := Nat.chineseRemainder (hnl.mul_left hml) b.val z'
  have xr : (x' : ℤ) ≡ x [ZMOD (n : ℤ)] := by
    have e : (x' : ℤ) = x % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
    rw [e]
    exact Int.emod_emod _ _
  have yr : (y' : ℤ) ≡ y [ZMOD (m : ℤ)] := by
    have e : (y' : ℤ) = y % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
    rw [e]
    exact Int.emod_emod _ _
  have zr : (z' : ℤ) ≡ z [ZMOD (l : ℤ)] := by
    have e : (z' : ℤ) = z % (l : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
    rw [e]
    exact Int.emod_emod _ _
  have h₁ := a.property.1
  have h₂ : (a.val : ℤ) ≡ b.val [ZMOD (n * m : ℕ)] := by exact_mod_cast h₁
  have h₃ : (a.val : ℤ) ≡ z' [ZMOD (l : ℤ)] := by exact_mod_cast a.property.2
  have hb₁ : (b.val : ℤ) ≡ x' [ZMOD (n : ℤ)] := by exact_mod_cast b.property.1
  have hb₂ : (b.val : ℤ) ≡ y' [ZMOD (m : ℤ)] := by exact_mod_cast b.property.2
  exact ⟨a.val, (h₂.of_dvd (by exact_mod_cast (dvd_mul_right n m))).trans (hb₁.trans xr),
    (h₂.of_dvd (by exact_mod_cast (dvd_mul_left m n))).trans (hb₂.trans yr), h₃.trans zr⟩

theorem not_closeMod_of_abs {N r x : ℤ} (hN : 0 < N)
    (hr : r < |x|) (hspan : |x| + r < N) : ¬ CloseMod N r x := by
  rintro ⟨k, hk⟩
  by_cases h : k = 0
  · simp [h] at hk
    omega
  · have hpos : 0 ≤ |k| := abs_nonneg _
    have hne : |k| ≠ 0 := abs_ne_zero.mpr h
    have hle : N ≤ |k * N| := by
      rw [abs_mul, abs_of_pos hN]
      exact le_mul_of_one_le_left hN.le (by omega)
    have ht := abs_sub_le 0 x (k * N)
    simp only [zero_sub, abs_neg] at ht
    omega

private theorem exists_positive_multiple_large (M : ℕ) (hM : 0 < M) (E : ℤ) :
    ∃ β : ℤ, (M : ℤ) ∣ β ∧ 0 < β ∧ E < β := by
  let β := (M : ℤ) * (|E| + 1)
  have hn : (1 : ℤ) ≤ M := by exact_mod_cast Nat.succ_le_of_lt hM
  have hle : |E| + 1 ≤ β := le_mul_of_one_le_left (by positivity) hn
  have habs := le_abs_self E
  have hnabs := abs_nonneg E
  exact ⟨β, dvd_mul_right _ _, by omega, by omega⟩

/-- Choose all (P_i) on an arbitrarily large common scale. The argument also
gives separation when the congruence data vary with the template. -/
theorem exists_deep_lengths {C : Type*} [Finite C] {k n ell M : ℕ}
    (hn : 0 < n) (hell : 0 < ell) (hM : 0 < M)
    (m : C → ℕ) (hm : ∀ c, 0 < m c)
    (hnell : n.Coprime ell) (hnm : ∀ c, n.Coprime (m c)) (hellm : ∀ c, ell.Coprime (m c))
    (x y : Fin k → ℤ) (z : C → ℤ) (scale : ℤ) (hscale : 0 ≤ scale) :
    ∃ (N : ℤ) (P : C → Fin k → ℤ), (M : ℤ) ∣ N ∧ scale < N ∧
      (∀ c i, P c i ≡ x i [ZMOD (n : ℤ)] ∧ P c i ≡ y i [ZMOD (ell : ℤ)] ∧
        P c i ≡ z c [ZMOD (m c : ℤ)] ∧ 28 * N < 100 * P c i ∧ 100 * P c i < 30 * N) ∧
      (∀ c c' i j, i ≠ j → ¬ CloseMod N scale (P c i - P c' j)) ∧
      ∀ c c' a b (i j i' j' : Fin k), i ≠ j → i' ≠ j' →
        (i, j) ≠ (i', j') →
        ¬ CloseMod N scale ((P c i - P c' j) - (P a i' - P b j')) := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let E : ℤ := 1 + ∑ c : C, ((n * ell * m c : ℕ) : ℤ)
  have hE : 0 < E := by unfold E; positivity
  have hEbound (c : C) : ((n * ell * m c : ℕ) : ℤ) < E := by
    have hs := Finset.single_le_sum (f := fun c : C => ((n * ell * m c : ℕ) : ℤ))
        (fun c _ => by positivity) (Finset.mem_univ c)
    unfold E
    omega
  obtain ⟨β, hβM, hβ, hlarge⟩ := exists_positive_multiple_large M hM (100 * (E + scale + 1))
  let R : ℤ := 3 ^ (k + 1)
  let N : ℤ := 100 * R * β
  have hR : 0 < R := by positivity
  have hN : 0 < N := mul_pos (mul_pos (by decide) hR) hβ
  let bas (i : Fin k) : ℤ := 28 * R * β + β * (3 : ℤ) ^ i.val
  have hpow (i : Fin k) : (3 : ℤ) ^ i.val < R :=
    powThree_strict (show i.val < k + 1 by omega)
  have hβR : β ≤ β * R := le_mul_of_one_le_right hβ.le (by omega)
  have hScaleN : scale < N := by
    have hN' : 100 * β ≤ N := by dsimp [N]; nlinarith
    omega
  have hP (c : C) (i : Fin k) :
      ∃ v : ℤ, v ≡ x i [ZMOD (n : ℤ)] ∧ v ≡ y i [ZMOD (ell : ℤ)] ∧
        v ≡ z c [ZMOD (m c : ℤ)] ∧ bas i ≤ v ∧ v < bas i + E := by
    obtain ⟨r, hrn, hrell, hrm⟩ := int_crt_three hn hell (hm c) hnell (hnm c) (hellm c) (x i) (y i) (z c)
    have hmL : 0 < (n : ℤ) * ell * m c := by
      have hm' : (0 : ℤ) < m c := by exact_mod_cast hm c
      have hn' : (0 : ℤ) < n := by exact_mod_cast hn
      have he' : (0 : ℤ) < ell := by exact_mod_cast hell
      positivity
    obtain ⟨v, hv, hlo, hhi⟩ := mod_near_rep (x := bas i) (r := r) hmL
    have hl := hEbound c
    push_cast at hl
    exact ⟨v, (hv.of_dvd (dvd_mul_right _ _ |>.trans (dvd_mul_right _ _))).trans hrn,
      (hv.of_dvd (dvd_mul_left _ _ |>.trans (dvd_mul_right _ _))).trans hrell,
      (hv.of_dvd (dvd_mul_left _ _)).trans hrm, hlo, by omega⟩
  choose P hPn hPell hPm hlo hhi using hP
  have hPerturb (a b : C) (i j : Fin k) :
      |P a i - P b j - β * ((3 : ℤ) ^ i.val - 3 ^ j.val)| ≤ 2 * E := by
    have h₁ := hlo a i
    have h₂ := hhi a i
    have h₃ := hlo b j
    have h₄ := hhi b j
    dsimp [bas] at h₁ h₂ h₃ h₄
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hBase (i j : Fin k) : |(3 : ℤ) ^ i.val - 3 ^ j.val| ≤ R := by
    have hi := hpow i
    have hj := hpow j
    have h1 : (0 : ℤ) ≤ 3 ^ i.val := by positivity
    have h2 : (0 : ℤ) ≤ 3 ^ j.val := by positivity
    exact abs_le.mpr ⟨by omega, by omega⟩
  have hFar (u q : ℤ) (hq : q ≠ 0) (hqr : |q| ≤ 2 * R)
      (he : |u - β * q| ≤ 4 * E) : ¬ CloseMod N scale u := by
    have hβq : β ≤ |β * q| := by
      rw [abs_mul, abs_of_pos hβ]
      exact le_mul_of_one_le_right hβ.le (by
        have := abs_ne_zero.mpr hq
        have := abs_nonneg q
        omega)
    have ha := abs_sub_le (β * q) u 0
    rw [abs_sub_comm (β * q) u, sub_zero, sub_zero] at ha
    have hb : |β * q| ≤ β * (2 * R) := by
      rw [abs_mul, abs_of_pos hβ]
      exact mul_le_mul_of_nonneg_left hqr hβ.le
    have hc := abs_sub_le u (β * q) 0
    rw [sub_zero, sub_zero] at hc
    apply not_closeMod_of_abs hN
    · omega
    · dsimp [N]
      nlinarith
  refine ⟨N, P, hβM.trans (dvd_mul_left _ _), hScaleN, ?_, ?_, ?_⟩
  · intro c i
    refine ⟨hPn c i, hPell c i, hPm c i, ?_, ?_⟩
    · have hpos : 0 < β * (3 : ℤ) ^ i.val := by positivity
      dsimp [N, bas] at hlo ⊢
      have := hlo c i
      nlinarith
    · have hpow := mul_lt_mul_of_pos_left (hpow i) hβ
      have hhi := hhi c i
      dsimp [N, bas] at hhi ⊢
      nlinarith
  · intro c c' i j he
    apply hFar _ ((3 : ℤ) ^ i.val - 3 ^ j.val)
    · exact sub_ne_zero.mpr (fun e => he (Fin.ext (powThree_strict.injective e)))
    · have := hBase i j
      omega
    · exact (hPerturb c c' i j).trans (by omega)
  · intro c c' a b i j i' j' he he' hp
    let q := ((3 : ℤ) ^ i.val - 3 ^ j.val) - (3 ^ i'.val - 3 ^ j'.val)
    apply hFar _ q
    · intro hz
      have eq := powThree_difference_inj (fun e => he (Fin.ext e)) (fun e => he' (Fin.ext e))
        (sub_eq_zero.mp hz)
      exact hp (Prod.ext (Fin.ext eq.1) (Fin.ext eq.2))
    · exact (abs_sub _ _).trans (by have := hBase i j; have := hBase i' j'; omega)
    · have h1 := hPerturb c c' i j
      have h2 := hPerturb a b i' j'
      have e : ((P c i - P c' j) - (P a i' - P b j')) - β * q =
        ((P c i - P c' j) - β * ((3 : ℤ) ^ i.val - 3 ^ j.val)) -
        ((P a i' - P b j') - β * ((3 : ℤ) ^ i'.val - 3 ^ j'.val)) := by
        dsimp [q]
        ring
      rw [e]
      exact (abs_sub _ _).trans (by omega)

end StarHeight.Params
