module

public import StarHeight.Delivery

/-! A common final shear remains valid under any number of insertions
of whole turns. The datum transported to the cut is the same for every
possible input vector. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program
open OAI.GeneralizedStarHeight LocalMarkers WordIntervals RightRegular
open EarlyState DeepProducts

variable {α W M : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N : ℕ}
  (P : Program α W M g K r d N) {f v : ℤ → α} {k u b : ℤ} {p : ℕ}

structure Insert (P : Program α W M g K r d N)
    (f v : ℤ → α) (base k : ℤ) (j : ℕ) : Prop where
  turns : ∃ p : ℕ, 0 < p ∧ Function.Periodic v (p:ℤ) ∧
    p * (Fintype.card M).factorial ∣ N ∧
      base + 40*P.E.scale.width ≤ k - Fintype.card M * (p:ℤ)
  pure : AgreesOn f v (base+40*P.E.scale.width) (k + (j*N:ℕ))

variable {P : Program α W M g K r d N} {j : ℕ} {base : ℤ}

namespace Insert

theorem fits (h : P.Insert f v base k j) : base+40*P.E.scale.width ≤ k := by
  obtain ⟨p,_,_,_,hm⟩ := h.turns
  exact hm.trans (sub_le_self _ (by positivity))

theorem same (h : P.Insert f v base k j) (he : k + (j*N:ℕ) ≤ b) :
    product P.T f (base+40*P.E.scale.width) b =
      P.tailProduct f v (k + (j*N:ℕ)) (base + (j*N:ℕ)) b := by
  obtain ⟨p,_,hp,hpN,hm⟩ := h.turns
  let u := base+40*P.E.scale.width
  let a : ℤ := (j*N:ℕ)
  have hpos : 0 ≤ a := by unfold a;positivity
  have hfit : u ≤ k := h.fits
  have hl := absorb_blocks P.T hp hpN j hm
    (f := f) (fun i hi hi' => h.pure i (hm.trans hi) hi')
  have hr := translated_tail_product P.T hp (dvd_trans (dvd_mul_right _ _) hpN)
    j hfit (f := f) (fun i hi hi' => h.pure i hi (by omega))
    (fun i hi hi' => h.pure i ((le_add_of_nonneg_right hpos).trans hi) hi')
  rw [P.tailProduct_eq (by
    rw [add_right_comm base]
    exact fun i hi hi' => h.pure i ((le_add_of_nonneg_right hpos).trans hi) hi') (by
      rw [add_right_comm base];omega),add_right_comm base ((j*N:ℕ):ℤ)]
  exact (product_append P.T f (h.fits.trans (le_add_of_nonneg_right hpos)) he).trans
    ((congrArg (· * product P.T f (k+a) b) (hl.trans hr.symm)).trans
      (product_append P.T f (add_le_add_left hfit a) he).symm)

theorem transport (h : P.Insert f v base k j) (he : k + (j*N:ℕ) ≤ b)
    (x : Space M) (ρ : V M) :
    let u := base+40*P.E.scale.width
    let u' := base+ (j*N:ℕ)+40*P.E.scale.width
    L (product P.T f u' b) (shear ρ (L (product P.T f u u') x)) =
      L (P.tailProduct f v (k+(j*N:ℕ)) (base+(j*N:ℕ)) b) (shear ρ x) := by
  let a : ℤ := (j*N:ℕ)
  have hpos : 0 ≤ a := by unfold a;positivity
  have h₀ := h.fits
  have h₁ : base+a+40*P.E.scale.width ≤ k+a := by omega
  have h₂ : base+40*P.E.scale.width ≤ base+a+40*P.E.scale.width := by omega
  have hh := h.same he
  dsimp only
  rw [L_transport,L_append,←product_append P.T f h₂ (h₁.trans he),hh]
  rw [P.tailProduct_eq (fun i hi hi' => h.pure i (h₂.trans hi) hi') (h₁.trans he),L_transport]

end Insert
end StarHeight.EarlyPlan.Program
