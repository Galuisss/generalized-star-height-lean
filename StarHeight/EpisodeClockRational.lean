module

public import StarHeight.EpisodeClockVelocity

@[expose] public section

namespace StarHeight
namespace EpisodeClock

open OAI.GeneralizedStarHeight
open Finset

variable {D : Type*} [Fintype D]

/-- Nonzero numerators preserve the full product grid along any coprime step. -/
theorem rational_clock_net (n a : D → ℕ) (hn : ∀ c, 0 < n c)
    (hpair : Pairwise (Function.onFun Nat.Coprime n)) (hcop : ∀ c, Nat.Coprime (a c) (n c))
    (b : ℕ) (hb : ∀ c, Nat.Coprime b (n c)) {ρ : ℝ} (hρ : 0 < ρ)
    (hmesh : ∀ c, 1 / (2 * (n c : ℝ)) < ρ) (v : D → UnitAddCircle) :
    ∃ k : ℕ, k < ∏ c, n c ∧
      dist (PeriodicClock.speedMap (fun c => (a c : ℝ) / n c) (k * b)) v < ρ := by
  classical
  let _ (c : D) : NeZero (n c) := ⟨(hn c).ne'⟩
  choose j hj using fun c => RobustClock.grid_near (n c) (hn c) (-v c)
  let unit (c : D) := ZMod.unitOfCoprime (a c) (hcop c)
  let grid (c : D) : ZMod (n c) := ↑(unit c)⁻¹ * (j c : ℕ)
  let j' (c : D) : Fin (n c) := ⟨(grid c).val, ZMod.val_lt _⟩
  obtain ⟨k, hk, hkc⟩ := PeriodicClock.crt_grid n hn hpair b hb j'
  refine ⟨k, hk, (dist_pi_lt_iff hρ).mpr (fun c => ?_)⟩
  have hkc' : (((k * b * a c : ℕ) : ZMod (n c))) = (j c : ℕ) := by
    push_cast
    rw [← Nat.cast_mul k b, hkc c]
    change (↑(grid c).val : ZMod (n c)) * (a c : ZMod (n c)) = (j c : ℕ)
    rw [ZMod.natCast_zmod_val]
    dsimp [grid]
    rw [mul_right_comm, ← ZMod.coe_unitOfCoprime (a c) (hcop c), Units.inv_mul, one_mul]
  have hgrid : PeriodicClock.speedMap (fun c => (a c : ℝ) / n c) (k * b) c =
      ZMod.toAddCircle ((k * b * a c : ℕ) : ZMod (n c)) := by
    rw [ZMod.toAddCircle_natCast, PeriodicClock.speedMap_apply]
    push_cast
    rw [mul_div_assoc, mul_assoc]
  rw [hgrid, hkc', ZMod.toAddCircle_natCast, dist_eq_norm]
  have hnear := hj c
  rw [neg_add_eq_sub] at hnear
  exact hnear.trans_lt (hmesh c)

theorem approximate_closed_unit_speeds (v : D → ℝ) (hv : ∀ c, 0 ≤ v c ∧ v c < 1)
    (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n a : D → ℕ, Function.Injective n ∧
      (∀ c, Nat.Prime (n c) ∧ L < n c ∧ 1 ≤ a c ∧ a c < n c) ∧
      ∀ c, |(a c : ℝ) / n c - v c| < ε := by
  classical
  let mix := min (ε / 2) (1 / 2 : ℝ)
  let w (c : D) := (1 - mix) * v c + mix / 2
  have hmix : 0 < mix := lt_min (half_pos hε) (by norm_num)
  have hmix₁ : mix ≤ 1 / 2 := min_le_right _ _
  have hmix₂ : mix ≤ ε / 2 := min_le_left _ _
  have hw (c) : 0 < w c ∧ w c < 1 := by
    have h := mul_nonneg (show 0 ≤ 1 - mix by linarith) (hv c).1
    have h' := mul_lt_mul_of_pos_left (hv c).2 (show 0 < 1 - mix by linarith)
    dsimp [w]
    constructor <;> linarith
  have hd (c) : |w c - v c| ≤ ε / 2 := by
    have h : w c - v c = mix * (1 / 2 - v c) := by dsimp [w]; ring
    rw [h, abs_mul, abs_of_pos hmix]
    have hb : |1 / 2 - v c| ≤ 1 := abs_le.mpr ⟨by linarith [(hv c).2], by linarith [(hv c).1]⟩
    exact (mul_le_of_le_one_right hmix.le hb).trans hmix₂
  obtain ⟨n, a, hn, ha, hclose⟩ := PeriodicClock.approximate_speeds w hw L (half_pos hε)
  refine ⟨n, a, hn, ha, ?_⟩
  intro c
  linarith [abs_sub_le ((a c : ℝ) / n c) (w c) (v c), hclose c, hd c]

variable {T C : Type*} [Fintype T] [DecidableEq T] [Fintype C] {A O : Finset ℤ}

theorem Specification.rationalize (S : Specification T C A O) (steps : Finset ℕ)
    (hsteps : ∀ b ∈ steps, 0 < b) (L : ℕ) :
    ∃ n a : ClockIndex T C → ℕ, Function.Injective n ∧
      (∀ c, Nat.Prime (n c) ∧ L < n c ∧ 1 ≤ a c ∧ a c < n c) ∧
      (∀ c, |(a c : ℝ) / n c - S.speed c| < S.tolerance) ∧
      PeriodicClock.speedMap (fun c => (a c : ℝ) / n c) (∏ c, n c : ℕ) = 0 ∧
      ∀ b ∈ steps, ∀ z : Vector T C, ∃ k : ℕ, k < ∏ c, n c ∧
        dist (PeriodicClock.speedMap (fun c => (a c : ℝ) / n c) (k * b)) z < S.radius / 4 := by
  classical
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / S.radius)
  let Q := max (max L M) (steps.sup id)
  obtain ⟨n, a, hn, ha, hclose⟩ :=
    approximate_closed_unit_speeds S.speed S.speed_bounds Q S.tolerance_pos
  have hn₀ (c) : 0 < n c := (ha c).1.pos
  have hQ (c) : L < n c :=
    (le_max_left L M).trans_lt ((le_max_left _ _).trans_lt (ha c).2.1)
  refine ⟨n, a, hn, fun c => ⟨(ha c).1, hQ c, (ha c).2.2⟩, hclose,
    PeriodicClock.period n a hn₀, ?_⟩
  have hpair : Pairwise (Function.onFun Nat.Coprime n) := by
    intro i j hij
    exact (Nat.coprime_primes (ha i).1 (ha j).1).mpr (hn.ne hij)
  have hcop (b c) (hb₀ : 0 < b) (hb₁ : b < n c) : Nat.Coprime b (n c) := by
    rw [Nat.coprime_comm, (ha c).1.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt hb₀ hb₁
  intro b hb z
  have hcop_a (c) : Nat.Coprime (a c) (n c) :=
    hcop (a c) c ((ha c).2.2.1) (ha c).2.2.2
  have hcop_b (c) : Nat.Coprime b (n c) := hcop b c (hsteps b hb)
    ((Finset.le_sup (f := id) hb).trans_lt ((le_max_right _ _).trans_lt (ha c).2.1))
  have hmesh (c) : 1 / (2 * (n c : ℝ)) < S.radius / 4 := by
    have hnM : M < n c := (le_max_right L M).trans_lt ((le_max_left _ _).trans_lt (ha c).2.1)
    have hnR : (2 : ℝ) / S.radius < (n c : ℝ) := hM.trans (by exact_mod_cast hnM)
    have hr := (div_lt_iff₀ S.radius_pos).mp hnR
    have hp : (0 : ℝ) < n c := by exact_mod_cast hn₀ c
    exact (div_lt_iff₀ (by positivity : 0 < 2 * (n c : ℝ))).mpr (by linarith)
  exact rational_clock_net n a hn₀ hpair hcop_a b hcop_b (by linarith [S.radius_pos]) hmesh z

end EpisodeClock
end StarHeight
