module

public import StarHeight.PowersCyclic
public import OAI.Computability.StarHeight.Actions
public import OAI.Computability.StarHeight.Markers
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace StarHeight.Powers

open OAI.GeneralizedStarHeight

variable {M : Type*}

abbrev State := RightRegular.V

def bitEquiv : ZMod 2 ≃ Bool where
  toFun z := decide (z = 1)
  invFun b := if b then (1 : ZMod 2) else 0
  left_inv z := by
    fin_cases z
    · change (if decide ((0 : ZMod 2) = 1) then (1 : ZMod 2) else 0) = 0
      decide
    · change (if decide ((1 : ZMod 2) = 1) then (1 : ZMod 2) else 0) = 1
      decide
  right_inv b := by cases b <;> decide

private theorem bitEquiv_add (x y : ZMod 2) :
    bitEquiv (x + y) = (bitEquiv x ^^ bitEquiv y) := by
  fin_cases x <;> fin_cases y <;> decide

def stateBits : State M ≃ (M → Bool) := Equiv.piCongrRight fun _ => bitEquiv

private theorem stateBits_add (x y : State M) :
    stateBits (x + y) = fun i => stateBits x i ^^ stateBits y i := by
  funext i
  exact bitEquiv_add (x i) (y i)

private theorem stateBits_zero :
    stateBits (0 : State M) = fun _ => false := by
  funext i
  rfl

/-- A uniform eventual period for powers in a finite monoid. -/
noncomputable def monoidPeriod (M : Type*) := (Nat.card M).factorial

theorem monoidPeriod_pos : 0 < monoidPeriod M := Nat.factorial_pos _

theorem pow_eq_natural_residue [Monoid M] [Finite M] (g : M) (n : ℕ)
    (hn : monoidPeriod M ≤ n) :
    g ^ (monoidPeriod M + n % monoidPeriod M) = g ^ n := by
  let := Fintype.ofFinite M
  let τ := monoidPeriod M
  have ht : 0 < τ := monoidPeriod_pos
  have hbound : Fintype.card M ≤ τ := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.self_le_factorial _
  have hq : 1 ≤ n / τ := (Nat.le_div_iff_mul_le ht).mpr (by simpa using hn)
  have he : τ + n % τ + (n / τ - 1) * τ = n := by
    have h := Nat.mod_add_div n τ
    rw [Nat.mul_comm τ] at h
    have h' := Nat.mul_sub_right_distrib (n / τ) 1 τ
    rw [Nat.one_mul] at h'
    have hle := Nat.mul_le_mul_right τ hq
    rw [Nat.one_mul] at hle
    omega
  have hp := FiniteMonoidPeriod.pow_factorial g (k := τ + n % τ) (by omega) (n / τ - 1)
  have hτ : (Fintype.card M).factorial = τ := by rw [← Nat.card_eq_fintype_card]; rfl
  rw [hτ, he] at hp
  exact hp.symm

section Cuts

variable [Monoid M] [Finite M] {m : ℕ} (S : BinarySumScheme M m)

/-- The left test of the cyclic encoding, expressed on the copy count. -/
def cutLeft (τ : ℕ) (x : State M) (s : ℕ) : Prop :=
  s % τ = 0 ∧ (↑(s / τ) : ZMod m) ∈ S.left (stateBits x)

/-- The right test reads both the translation and the residual monoid power. -/
def cutRight (τ : ℕ) (g : M) (y : State M) (q : ℕ) : Prop :=
  ∃ z : State M, (↑(q / τ) : ZMod m) ∈ S.right (stateBits z) ∧
    RightRegular.action M (g ^ (τ + q % τ)) z = y

/-- The affine transfer associated with a full aligned core. -/
noncomputable def powerTransition (τ : ℕ) (g : M) (n : ℕ) (x : State M) : State M :=
  RightRegular.action M (g ^ (τ + n % τ)) (x + stateBits.symm (S.shift (↑(n / τ) : ZMod m)))

theorem powerTransition_difference (g : M) {n : ℕ} (hn : monoidPeriod M ≤ n) (x : State M) :
    powerTransition S (monoidPeriod M) g n x =
      RightRegular.action M (g ^ n) x + powerTransition S (monoidPeriod M) g n 0 := by
  simp only [powerTransition, map_add, zero_add, pow_eq_natural_residue g n hn]

omit [Monoid M] [Finite M] in
theorem cutLeft_zero (τ : ℕ) : cutLeft S τ 0 0 := by
  simpa [cutLeft, stateBits_zero] using S.zero_left

theorem cutRight_zero (τ : ℕ) (g : M) : cutRight S τ g 0 0 := by
  refine ⟨0, ?_, by simp⟩
  simpa [stateBits_zero] using S.zero_right

private theorem add_of_mod_zero {τ s q : ℕ} (ht : 0 < τ) (hs : s % τ = 0) :
    (s + q) / τ = s / τ + q / τ ∧ (s + q) % τ = q % τ := by
  have h := Nat.div_add_mod s τ
  rw [hs, Nat.add_zero] at h
  constructor
  · conv_lhs => rw [← h, Nat.add_comm]
    rw [Nat.add_mul_div_left _ _ ht, Nat.add_comm]
  · conv_lhs => rw [← h, Nat.add_comm]
    apply Nat.add_mul_mod_self_left

theorem cut_sound {τ : ℕ} (ht : 0 < τ) {g : M} {x y : State M} {s q : ℕ}
    (hs : cutLeft S τ x s) (hq : cutRight S τ g y q) :
    powerTransition S τ g (s + q) x = y := by
  obtain ⟨z, hz, rfl⟩ := hq
  obtain ⟨hd, hr⟩ := add_of_mod_zero ht (q := q) hs.1
  have hb := (S.sum_iff (stateBits x) (stateBits z) (↑((s + q) / τ) : ZMod m)).mp
    (by rw [hd, Nat.cast_add]; exact Set.add_mem_add hs.2 hz)
  have he : z = x + stateBits.symm (S.shift (↑((s + q) / τ) : ZMod m)) := by
    apply stateBits.injective
    simpa [stateBits_add] using hb
  unfold powerTransition
  rw [hr, ← he]

private theorem add_period_residues {τ N : ℕ} (ht : 0 < τ) (hN : τ * m ∣ N)
    (a k : ℕ) :
    ((↑((a + N * k) / τ) : ZMod m) = ↑(a / τ)) ∧
      (a + N * k) % τ = a % τ := by
  obtain ⟨u, rfl⟩ := hN
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.add_mul_div_left _ _ ht, Nat.add_mul_mod_self_left]
  simp

omit [Monoid M] [Finite M] in
theorem cutLeft_add_period {τ N : ℕ} (ht : 0 < τ) (hN : τ * m ∣ N)
    (x : State M) (s k : ℕ) :
    cutLeft S τ x (s + N * k) ↔ cutLeft S τ x s := by
  simp only [cutLeft, (add_period_residues ht hN s k).1, (add_period_residues ht hN s k).2]

theorem cutRight_add_period {τ N : ℕ} (ht : 0 < τ) (hN : τ * m ∣ N)
    (g : M) (y : State M) (q k : ℕ) :
    cutRight S τ g y (q + N * k) ↔ cutRight S τ g y q := by
  simp only [cutRight, (add_period_residues ht hN q k).1, (add_period_residues ht hN q k).2]

theorem cut_sound_padded {τ N : ℕ} (ht : 0 < τ) (hN : τ * m ∣ N)
    {g : M} {x y : State M} {s k q : ℕ}
    (hs : cutLeft S τ x s) (hq : cutRight S τ g y q) :
    powerTransition S τ g (s + N * k + q) x = y := by
  rw [show s + N * k + q = s + (q + N * k) by omega]
  exact cut_sound S ht hs ((cutRight_add_period S ht hN g y q k).mpr hq)


/-- A sufficiently long core has bounded visible ends with any prescribed
lower bound and a middle made of full padding blocks. -/
theorem cut_complete {τ N : ℕ} (ht : 0 < τ) (hm : 0 < m) (hN : τ * m ∣ N) (hNpos : 0 < N)
    (g : M) (x : State M) (L n : ℕ) (hn : 2 * (N * (L + 2)) ≤ n) :
    ∃ s q k : ℕ, L ≤ s ∧ s < N * (L + 2) ∧ L ≤ q ∧ q < N * (L + 2) ∧
      n = s + N * k + q ∧
      cutLeft S τ x s ∧ cutRight S τ g (powerTransition S τ g n x) q := by
  let := NeZero.of_pos hm
  let z := x + stateBits.symm (S.shift (↑(n / τ) : ZMod m))
  have hz : stateBits z = fun i => stateBits x i ^^ S.shift (↑(n / τ) : ZMod m) i := by
    simp [z, stateBits_add]
  obtain ⟨a, ha, b, hb, hab⟩ := (S.sum_iff (stateBits x) (stateBits z) _).mpr hz
  let s := τ * a.val + N * (L + 1)
  have hmul : τ * m ≤ N := Nat.le_of_dvd hNpos hN
  have ha' : τ * a.val < N := (Nat.mul_lt_mul_of_pos_left a.val_lt ht).trans_le hmul
  have hlo : L ≤ N * (L + 1) := by
    have h := Nat.mul_le_mul_right (L + 1) (show 1 ≤ N by omega)
    rw [Nat.one_mul] at h
    omega
  have hmul₂ : N * (L + 2) = N * (L + 1) + N := by
    rw [show L + 2 = (L + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
  have hsB : s < N * (L + 2) := by dsimp [s]; omega
  have hsL : L ≤ s := by dsimp [s]; omega
  have hsmod : s % τ = 0 := by
    change (τ * a.val + N * (L + 1)) % τ = 0
    rw [(add_period_residues ht hN (τ * a.val) (L + 1)).2]
    exact Nat.mul_mod_right τ _
  have hscast : (↑(s / τ) : ZMod m) = a := by
    change (↑((τ * a.val + N * (L + 1)) / τ) : ZMod m) = a
    rw [(add_period_residues ht hN (τ * a.val) (L + 1)).1, Nat.mul_div_cancel_left _ ht]
    exact ZMod.natCast_zmod_val a
  have hleft : cutLeft S τ x s := ⟨hsmod, hscast.symm ▸ ha⟩
  let q₀ := n - s
  have hnq : s + q₀ = n := by dsimp [q₀]; omega
  have hqB : N * (L + 2) ≤ q₀ := by omega
  have hqcast : (↑(q₀ / τ) : ZMod m) = b := by
    have h := (add_of_mod_zero ht (q := q₀) hsmod).1
    rw [hnq] at h
    rw [h, Nat.cast_add, hscast] at hab
    exact add_left_cancel hab.symm
  have hright : cutRight S τ g (powerTransition S τ g n x) q₀ := by
    refine ⟨z, hqcast.symm ▸ hb, ?_⟩
    have h := (add_of_mod_zero ht (q := q₀) hsmod).2
    rw [hnq] at h
    rw [powerTransition, h]
  let q := q₀ % N + N * (L + 1)
  have hqmod : q₀ = q₀ % N + N * (q₀ / N) := (Nat.mod_add_div q₀ N).symm
  have hq' : cutRight S τ g (powerTransition S τ g n x) q := by
    apply (cutRight_add_period S ht hN g _ _ _).mpr
    apply (cutRight_add_period S ht hN g _ _ _).mp
    exact hqmod ▸ hright
  have hqL : L ≤ q := by dsimp [q]; omega
  have hqB' : q < N * (L + 2) := by
    have := Nat.mod_lt q₀ hNpos
    dsimp [q]
    omega
  have hdiv : L + 1 ≤ q₀ / N := (Nat.le_div_iff_mul_le hNpos).mpr (by
    rw [Nat.mul_comm]
    omega)
  let k := q₀ / N - (L + 1)
  have hkj : (L + 1) + k = q₀ / N := by dsimp [k]; omega
  have hk : N * (L + 1) + N * k = N * (q₀ / N) := by rw [← Nat.mul_add, hkj]
  refine ⟨s, q, k, hsL, hsB, hqL, hqB', ?_, hleft, hq'⟩
  dsimp [q]
  omega

end Cuts

end StarHeight.Powers
