module

public import StarHeight.ParamsLengths
public import Mathlib.Data.Nat.GCD.BigOperators

/-! Choose the normalization stride and the common period of the deep lengths. -/

@[expose] public section

open StarHeight.EpisodeDeep
open scoped BigOperators

namespace StarHeight.Params

theorem coprime_prod_primes_of_lt {D : Type*} [Fintype D] {a : D → ℕ} {m : ℕ}
    (hm : 0 < m) (ha : ∀ c, Nat.Prime (a c) ∧ m < a c) :
    (∏ c, a c).Coprime m := by
  exact Nat.Coprime.prod_left fun c _ =>
    Nat.coprime_of_lt_prime hm.ne' (ha c).2 (ha c).1

theorem coprime_factorial_prod_primes {D : Type*} [Fintype D] {a : D → ℕ} {m : ℕ}
    (ha : ∀ c, Nat.Prime (a c) ∧ m < a c) : (∏ c, a c).Coprime m.factorial := by
  apply Nat.Coprime.prod_left
  intro c _
  rw [Nat.coprime_factorial_iff (ha c).1.ne_one]
  simpa only [(ha c).1.minFac_eq] using (ha c).2

/-- Residues scaled by a common factor retain their separation in the circle. -/
theorem exists_stride_residues (k C : ℕ) (hC : 0 < C) (H : ℤ) (hH : 0 ≤ H) :
    ∃ (ell : ℕ) (r : Fin k → ℤ), 0 < ell ∧ H < (ell : ℤ) ∧ ell.Coprime C ∧ ell ≡ 1 [MOD C] ∧
      (∀ i, H < r i ∧ 100 * (r i + H) < (ell : ℤ)) ∧
      (∀ i j, i ≠ j → ¬ CloseMod ell H (r i-r j)) ∧
      ∀ i j i' j', i ≠ j → i' ≠ j' → (i,j) ≠ (i',j') →
        ¬ CloseMod ell H ((r i-r j)-(r i'-r j')) := by
  let S : ℤ := H + 1
  let E : ℤ := S * 3 ^ (k + 1)
  let L : ℕ := (1000 * (E + H + 1)).toNat
  let ell := 1 + L * C
  let r (i : Fin k) : ℤ := S * 3 ^ i.val
  have hS : 0 < S := by dsimp [S]; omega
  have hE : 0 < E := by unfold E; positivity
  have hL : (L : ℤ) = 1000 * (E + H + 1) :=
    Int.toNat_of_nonneg (by positivity)
  have hlarge : 1000 * (E + H + 1) < (ell : ℤ) := by
    have hle : (L : ℤ) ≤ (L : ℤ) * C :=
      le_mul_of_one_le_right (by positivity) (by exact_mod_cast hC)
    dsimp [ell]
    omega
  have hEll : (0 : ℤ) < ell := by omega
  have hr (i : Fin k) : 0 < r i ∧ r i < E := by
    unfold r E
    exact ⟨by positivity, mul_lt_mul_of_pos_left (powThree_strict (show i.val < k+1 by omega)) hS⟩
  have hsep {x : ℤ} (hx : x ≠ 0) (hspan : |S*x| ≤ 2*E) :
      ¬ CloseMod ell H (S*x) := by
    apply not_closeMod_of_abs hEll ?_ (by omega)
    rw [abs_mul, abs_of_pos hS]
    have hp : 0 < |x| := abs_pos.mpr hx
    have hh : S ≤ S * |x| := le_mul_of_one_le_right hS.le (by omega)
    exact (show H < S by dsimp [S]; omega).trans_le hh
  refine ⟨ell, r, by unfold ell; omega, by omega, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact ((Nat.coprime_add_mul_right_right C 1 L).mpr (Nat.coprime_one_right _)).symm
  · unfold ell Nat.ModEq
    rw [Nat.add_mul_mod_self_right]
  · intro i
    have hR : S ≤ r i := le_mul_of_one_le_right hS.le (one_le_pow₀ (by decide))
    exact ⟨by dsimp [S] at hR; omega,by linarith [(hr i).2]⟩
  · intro i j hij
    have he : r i-r j = S * ((3 : ℤ)^i.val-3^j.val) := by unfold r; ring
    rw [he]
    apply hsep
    · exact sub_ne_zero.mpr (fun h => hij (Fin.ext (powThree_strict.injective h)))
    · rw [← he]
      exact abs_le.mpr ⟨by linarith [(hr i).1, (hr j).2], by linarith [(hr i).2, (hr j).1]⟩
  · intro i j i' j' hij hij' hpair
    have he : (r i-r j)-(r i'-r j') =
        S * (((3 : ℤ)^i.val-3^j.val)-(3^i'.val-3^j'.val)) := by unfold r; ring
    rw [he]
    apply hsep
    · intro heq
      have eq := powThree_difference_inj (fun h => hij (Fin.ext h))
        (fun h => hij' (Fin.ext h)) (sub_eq_zero.mp heq)
      exact hpair (Prod.ext (Fin.ext eq.1) (Fin.ext eq.2))
    · rw [← he]
      exact abs_le.mpr ⟨by linarith [(hr i).1, (hr j).2, (hr i').2, (hr j').1],
        by linarith [(hr i).2, (hr j).1, (hr i').1, (hr j').2]⟩

/-- The restart length is a common multiple of the clock, stride, local
modulus, and every possible periodic cut step before adjoining the factor B. -/
theorem exists_restart_scale_dependent {C : Type*} [Finite C] {k n Be B τ d : ℕ}
    (hn : 0 < n) (hBe : 0 < Be) (hB : 0 < B) (hτ : 0 < τ)
    (hnB : n.Coprime B) (hnτ : n.Coprime τ) (hnd : n.Coprime d.factorial)
    (p : C → ℕ) (hp : ∀ c, 0 < p c ∧ p c ≤ d) (t : Fin k → ℤ) (z : C → ℤ)
    (H : ℤ) (E : ℕ → ℤ) (hH : 0 ≤ H) (hE : ∀ e, 0 ≤ E e) :
    ∃ (ell : ℕ) (r : Fin k → ℤ) (N : ℤ) (P : C → Fin k → ℤ),
      0 < ell ∧ H < (ell : ℤ) ∧ n.Coprime ell ∧ ell.Coprime B ∧ (ell : ℤ) ≡ 1 [ZMOD (B : ℤ)] ∧
      (n : ℤ) ∣ N ∧ ((Be * ell : ℕ) : ℤ) ∣ N ∧ (B : ℤ) ∣ N ∧
      (∀ q : ℕ, 0 < q → q ≤ d → ((q * τ : ℕ) : ℤ) ∣ N) ∧ E ell < N ∧
      1000 * ((Be : ℤ) * ell + E ell) < N ∧
      (∀ c i, P c i ≡ t i [ZMOD (n : ℤ)] ∧ P c i ≡ r i [ZMOD (ell : ℤ)] ∧
        P c i ≡ z c [ZMOD ((B.lcm (p c * τ) : ℕ) : ℤ)] ∧
        28*N < 100*P c i ∧ 100*P c i < 30*N) ∧
      (∀ i, ¬ CloseMod ell H (r i)) ∧
      (∀ c c' i j, i ≠ j → ¬ CloseMod N (E ell) (P c i-P c' j) ∧ ¬ CloseMod ell H (P c i-P c' j)) ∧
      ∀ c c' a b i j i' j', i ≠ j → i' ≠ j' → (i,j) ≠ (i',j') →
        ¬ CloseMod N (E ell) ((P c i-P c' j)-(P a i'-P b j')) ∧
        ¬ CloseMod ell H ((P c i-P c' j)-(P a i'-P b j')) := by
  let q := B * (τ * d.factorial)
  let m (c : C) := B.lcm (p c * τ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hdiv (c : C) : m c ∣ q := by
    apply Nat.lcm_dvd (dvd_mul_right _ _)
    rw [mul_comm (p c)]
    exact (Nat.mul_dvd_mul_left τ (Nat.dvd_factorial (hp c).1 (hp c).2)).trans (dvd_mul_left _ _)
  have hm (c : C) : 0 < m c := Nat.lcm_pos hB (Nat.mul_pos (hp c).1 hτ)
  obtain ⟨ell,r,he,hEH,hcop,hmod,hres,hpair,hquad⟩ :=
    exists_stride_residues k (n*q) (Nat.mul_pos hn hq) H hH
  have hne : n.Coprime ell := (hcop.of_dvd_right (dvd_mul_right _ _)).symm
  have hem (c : C) : ell.Coprime (m c) :=
    hcop.of_dvd_right ((hdiv c).trans (dvd_mul_left _ _))
  have hnm (c : C) : n.Coprime (m c) := (hnB.mul_right (hnτ.mul_right hnd)).of_dvd_right (hdiv c)
  let M := (n * (Be*ell)) * q
  let E' := 1000 * ((Be : ℤ) * ell + E ell + 1)
  have hM : 0 < M := by dsimp [M]; positivity
  have hEe := hE ell
  have hE' : 0 ≤ E' := by dsimp [E']; positivity
  have hEE : E ell ≤ E' := by
    have hBprod : 0 ≤ (Be : ℤ) * ell := by positivity
    dsimp [E']
    linarith
  obtain ⟨N,P,hN,hEN,hP,hNpair,hNquad⟩ :=
    exists_deep_lengths hn he hM m hm hne hnm hem t r z E' hE'
  have hD (x : ℕ) (hx : x ∣ M) : (x : ℤ) ∣ N := (by exact_mod_cast hx : (x : ℤ) ∣ (M : ℤ)).trans hN
  have hBcop : ell.Coprime B := hcop.of_dvd_right ((dvd_mul_right _ _).trans (dvd_mul_left _ _))
  have hBmod : (ell : ℤ) ≡ 1 [ZMOD (B : ℤ)] := by
    have hb : B ∣ n*q := (dvd_mul_right _ _).trans (dvd_mul_left _ _)
    exact_mod_cast hmod.of_dvd hb
  refine ⟨ell,r,N,P,he,hEH,hne,hBcop,hBmod,hD _ ((dvd_mul_right _ _).trans (dvd_mul_right _ _)),
    hD _ ((dvd_mul_left _ _).trans (dvd_mul_right _ _)),
    hD _ ((dvd_mul_right _ _).trans (dvd_mul_left _ _)),?_,hEE.trans_lt hEN,by dsimp [E'] at hEN; linarith,
    hP,?_,?_,?_⟩
  · intro x hx hxd
    apply hD
    have hd := Nat.mul_dvd_mul_left τ (Nat.dvd_factorial hx hxd)
    rw [mul_comm x]
    exact hd.trans ((dvd_mul_left _ _).trans (dvd_mul_left _ _))
  · intro i
    have h₀ := (hres i).1
    have h₁ := (hres i).2
    have hE : (0 : ℤ) < ell := by exact_mod_cast he
    have hr0 : 0 ≤ r i := hH.trans h₀.le
    rw [show r i = |r i| from (abs_of_nonneg hr0).symm] at h₀ h₁
    exact not_closeMod_of_abs hE h₀ (by omega)
  · intro a b i j hij
    refine ⟨fun h => hNpair a b i j hij (h.mono hEE), ?_⟩
    exact fun h => hpair i j hij ((CloseMod.congr ((hP a i).2.1.sub (hP b j).2.1)).mp h)
  · intro a b c e i j i' j' hij hij' hne'
    refine ⟨fun h => hNquad a b c e i j i' j' hij hij' hne' (h.mono hEE), ?_⟩
    have hCong := ((hP a i).2.1.sub (hP b j).2.1).sub ((hP c i').2.1.sub (hP e j').2.1)
    exact fun h => hquad i j i' j' hij hij' hne' ((CloseMod.congr hCong).mp h)

end StarHeight.Params
