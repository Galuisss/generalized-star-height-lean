module

public import StarHeight.EpisodeTuple
public import OAI.Computability.StarHeight.Actions

@[expose] public section

namespace StarHeight.DeepProducts

open OAI.GeneralizedStarHeight LocalMarkers WordIntervals

variable {α M : Type*} [Monoid M]
variable {f v : ℤ → α} {p N : ℕ} {u k : ℤ}

/-- Inserting blocks whose lengths are whole eventual-period multiples does
not change any product that already ends with sufficiently many turns. -/
theorem absorb_blocks [Fintype M] (T : FreeMonoid α →* M) (hPer : Function.Periodic v (p : ℤ))
    (hN : p * (Fintype.card M).factorial ∣ N) (j : ℕ)
    (hu : u ≤ k - Fintype.card M * (p : ℤ))
    (hAgrees : AgreesOn f v (k - Fintype.card M * (p : ℤ)) (k + (j * N : ℕ))) :
    product T f u (k + (j * N : ℕ)) = product T f u k := by
  obtain ⟨a, ha⟩ := hN
  have hmul : j * N = (j * a * (Fintype.card M).factorial : ℕ) * p := by rw [ha]; ring
  rw [hmul] at hAgrees ⊢
  have hcast : (((j * a * (Fintype.card M).factorial : ℕ) * p : ℕ) : ℤ) =
      ((j * a * (Fintype.card M).factorial : ℕ) : ℤ) * p := by push_cast; rfl
  rw [hcast] at hAgrees ⊢
  exact PeriodicCuts.fixed_prefix T hPer u k (j * a) hu hAgrees

/-- The product through the translated tail agrees with that of the original
tail when both are in the same periodic continuation. -/
theorem translated_tail_product (T : FreeMonoid α →* M) (hPer : Function.Periodic v (p : ℤ))
    (hN : p ∣ N) (j : ℕ) (h : u ≤ k)
    (h₀ : AgreesOn f v u k)
    (h₁ : AgreesOn f v (u + (j * N : ℕ)) (k + (j * N : ℕ))) :
    product T f (u + (j * N : ℕ)) (k + (j * N : ℕ)) = product T f u k := by
  have hPeriod : Function.Periodic v ((j * N : ℕ) : ℤ) := by
    obtain ⟨a, rfl⟩ := hN
    have hEq : ((j * (p * a) : ℕ) : ℤ) = ((j * a : ℕ) : ℤ) * p := by push_cast; ring
    rw [hEq]
    exact hPer.int_mul ((j * a : ℕ) : ℤ)
  rw [product_congr T (by omega) h₁, product_congr T h h₀]
  exact EpisodeTuple.product_period_translate T hPeriod

/-- Transporting a shear by the same number of complete blocks as a cut
preserves its effect at that cut. -/
theorem translated_shear [Finite M] (T : FreeMonoid α →* M) (hPer : Function.Periodic v (p : ℤ))
    (hN : p ∣ N) (j : ℕ) (h : u ≤ k)
    (h₀ : AgreesOn f v u k)
    (h₁ : AgreesOn f v (u + (j * N : ℕ)) (k + (j * N : ℕ)))
    (ρ : RightRegular.V M) (z : ZMod 2) :
    z • RightRegular.action M (product T f (u + (j * N : ℕ)) (k + (j * N : ℕ))) ρ =
      z • RightRegular.action M (product T f u k) ρ := by
  rw [translated_tail_product T hPer hN j h h₀ h₁]

end StarHeight.DeepProducts
