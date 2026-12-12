module

public import StarHeight.Sync

/-! Uniform bounds for the induction on pattern length.
Use the cofinal family of cutoffs R = 2^t. -/

@[expose] public section
namespace StarHeight
open Filter

def PolynomialBound (f : ℕ → ℕ) : Prop :=
  ∃ d : ℕ, ∀ᶠ t in atTop, f t ≤ t^d

namespace PolynomialBound
variable {f g : ℕ → ℕ}

theorem const (n : ℕ) : PolynomialBound (fun _ => n) :=
  ⟨1,by simpa using (eventually_ge_atTop n)⟩

theorem linear : PolynomialBound (fun t => t) := ⟨1,by simp⟩

theorem of_le (hg : PolynomialBound g) (h : ∀ t, f t ≤ g t) : PolynomialBound f := by
  obtain ⟨d,hd⟩ := hg
  exact ⟨d,hd.mono fun t ht => (h t).trans ht⟩

theorem add (hf : PolynomialBound f) (hg : PolynomialBound g) :
    PolynomialBound (fun t => f t + g t) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨e,he⟩ := hg
  refine ⟨max d e + 1,?_⟩
  filter_upwards [hd,he,eventually_ge_atTop 2] with t h₁ h₂ ht
  have h₃ := h₁.trans (Nat.pow_le_pow_right (show 0 < t by omega) (le_max_left d e))
  have h₄ := h₂.trans (Nat.pow_le_pow_right (show 0 < t by omega) (le_max_right d e))
  rw [pow_succ]
  exact (Nat.add_le_add h₃ h₄).trans (by rw [← Nat.mul_two];exact Nat.mul_le_mul_left _ ht)

theorem mul (hf : PolynomialBound f) (hg : PolynomialBound g) :
    PolynomialBound (fun t => f t * g t) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨e,he⟩ := hg
  refine ⟨d+e,?_⟩
  filter_upwards [hd,he] with t h₁ h₂
  rw [pow_add]
  exact Nat.mul_le_mul h₁ h₂

theorem pow (hf : PolynomialBound f) (d : ℕ) : PolynomialBound (fun t => f t ^ d) := by
  obtain ⟨i,hi⟩ := hf
  exact ⟨i*d,hi.mono fun t ht => by rw [pow_mul];exact Nat.pow_le_pow_left ht d⟩

theorem max (hf : PolynomialBound f) (hg : PolynomialBound g) :
    PolynomialBound (fun t => Max.max (f t) (g t)) :=
  (hf.add hg).of_le fun _ => by omega

theorem eventually_lt (hf : PolynomialBound f) : ∀ᶠ t in atTop, f t < 2^t := by
  obtain ⟨d,hd⟩ := hf
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one d (show (0:ℝ) ≤ 2⁻¹ by norm_num)
    (show (2:ℝ)⁻¹ < 1 by norm_num)
  filter_upwards [hd,ht.eventually (gt_mem_nhds zero_lt_one)] with t he hh
  apply lt_of_le_of_lt he
  change (t : ℝ)^d * (2⁻¹ : ℝ)^t < 1 at hh
  rw [inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)] at hh
  exact_mod_cast hh

end PolynomialBound

namespace CountTower

universe u
variable {α A : Type u} {R b : ℕ}

theorem overlapBound_le (T : CountTower α R A) (b : ℕ) :
    T.overlapBound b ≤ (1 + 4*b)^T.depth := by
  induction T with
  | letters => simp [overlapBound,depth]
  | step T _ _ _ ih =>
    rw [overlapBound,depth,pow_succ',add_mul,one_mul]
    exact Nat.add_le_add (Nat.one_le_iff_ne_zero.mpr (by positivity)) (Nat.mul_le_mul_left _ ih)

theorem Valid.mono {T : CountTower α R A} (h : T.Valid b) {c : ℕ} (hbc : b ≤ c) :
    T.Valid c := by
  induction T with
  | letters => trivial
  | step _ _ _ _ ih =>
    exact ⟨ih h.1,h.2.1,fun _ hw => (h.2.2.1 _ hw).trans hbc,h.2.2.2⟩

/-- One numerical threshold works for every tower with these depth and length bounds. -/
theorem eventually_sync [Finite α] (d : ℕ) {f g : ℕ → ℕ}
    (hf : PolynomialBound f) (hg : PolynomialBound g) :
    ∀ᶠ t in atTop, ∀ {A : Type u} (T : CountTower α (2^t) A),
      T.depth ≤ d → T.Valid (f t) → T.StarsAtMost (g t) := by
  have h := (((PolynomialBound.const 2).mul (((PolynomialBound.const 1).add
    ((PolynomialBound.const 4).mul hf)).pow d)).mul (hg.max hf)).eventually_lt
  filter_upwards [h,eventually_ge_atTop 1] with t ht ht'
  intro A T hd hv
  refine starsAtMost hv (by simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) ht') ?_
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    ((T.overlapBound_le _).trans (Nat.pow_le_pow_right (by omega) hd)))) ht

end CountTower
end StarHeight
