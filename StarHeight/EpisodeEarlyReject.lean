module

public import StarHeight.EarlyLanguage
public import StarHeight.DeepExclusion
public import StarHeight.ParamsEarly

@[expose] public section

namespace StarHeight.DeepExclusion

open OAI.GeneralizedStarHeight LocalMarkers StreamShift
open EpisodeTerminal EpisodeTerminal.Parameters DeepFilter
open scoped Classical

variable {α V ι : Type*} [AddCommGroup V]
  {A : Parameters α V} {J : Finset ι} {P : Positions ι} {f f' : ℤ → α} {k e : ℤ}
  {d M₀ : ℕ} {D : ℤ}

/-- An early receiving factor contains the seed and every preliminary test
before the two continuation-dependent exclusions are applied. -/
def allow (A : Parameters α V) (J : Finset ι) (P : Positions ι)
    (oneSided : (ℤ → α) → ℤ → Prop) (d M₀ : ℕ) (preliminary D : ℤ)
    (f : ℤ → α) (k e : ℤ) : Prop :=
  k+max (M₀ : ℤ) preliminary ≤ e ∧ EarlyAccept A J P oneSided f k e d M₀ D

theorem preliminary_reject {oneSided : (ℤ → α) → ℤ → Prop} {preliminary : ℤ}
    (h : oneSided f k) : ¬ allow A J P oneSided d M₀ preliminary D f k e :=
  fun ha => ha.2.1 h


theorem EarlySmall.congr (he : AgreesOn f f' k e) (hSeed : k+(M₀:ℤ) ≤ e)
    (hAdj : 0 < A.adjustLength) (h : EarlySmall A J P f k e d M₀ D) :
    EarlySmall A J P f' k e d M₀ D := by
  have hSeedEq (v : ℤ → α) : ShortContinuation d M₀ f k v ↔ ShortContinuation d M₀ f' k v :=
    EpisodeEnd.shortCont_congr (fun i hi hi' => he i hi (hi'.trans_le hSeed))
  cases h with
  | noSmall h => exact .noSmall (fun v hv => h v ((hSeedEq v).mpr hv))
  | small v q hv hf hshort hadj hclock hround =>
    have hq : q < e := by omega
    have hfirst : MarkerSearch.FirstAfter {x | f' x ≠ v x} k q := by
      refine ⟨by simpa only [Set.mem_ofPred_eq,←he q hf.2.1 hq] using hf.1,hf.2.1,?_⟩
      intro i hi hi'
      by_contra! hh
      exact (not_le.mpr hh) (hf.2.2 i (by simpa only [Set.mem_ofPred_eq,he i hi' (hh.trans hq)] using hi) hi')
    have hAnchor : A.adjustedAnchor f v q = A.adjustedAnchor f' v q := by
      simp only [adjustedAnchor,A.adjustmentSeed_congr (fun i hi hi' => he i (hf.2.1.trans hi) (hi'.trans_le hadj))]
    exact .small v q ((hSeedEq v).mp hv) hfirst hshort hadj
      (by simpa only [←hAnchor] using hclock) hround

theorem allow_congr {oneSided : (ℤ → α) → ℤ → Prop} {preliminary : ℤ}
    (he : AgreesOn f f' k e) (hAdj : 0 < A.adjustLength)
    (hOne : AgreesOn f f' k (k+preliminary) → (oneSided f k ↔ oneSided f' k))
    (h : allow A J P oneSided d M₀ preliminary D f k e) :
    allow A J P oneSided d M₀ preliminary D f' k e := by
  have hp : k+preliminary ≤ e := (add_le_add_right (le_max_right (M₀ : ℤ) preliminary) k).trans (by simpa [add_comm] using h.1)
  have hS : k+(M₀ : ℤ) ≤ e := (add_le_add_right (le_max_left (M₀ : ℤ) preliminary) k).trans (by simpa [add_comm] using h.1)
  exact ⟨h.1,mt (hOne (fun i hi hi' => he i hi (hi'.trans_le hp))).mpr h.2.1,
    h.2.2.congr he hS hAdj⟩

theorem EarlySmall.translate (hAdjust : ∀ v v' a, A.adjustment (shift v a) (shift v' a) = A.adjustment v v')
    (h : EarlySmall A J P f k e d M₀ D) (a : ℤ) :
    EarlySmall A J P (shift f a) (k+a) (e+a) d M₀ D := by
  cases h with
  | noSmall h =>
    refine .noSmall (fun v hv => h (shift v (-a)) ?_)
    have ht := StreamShift.continuation hv (-a)
    have he : shift (shift f a) (-a) = f := by funext i; simp [shift]
    rwa [he,add_assoc,add_neg_cancel,add_zero] at ht
  | small v q hv hf hshort hadj hclock hround =>
    have hBound := hf.2.1
    have hFirst : MarkerSearch.FirstAfter {i | shift f a i ≠ shift v a i} (k+a) (q+a) := by
      refine ⟨by simpa using hf.1,by omega,?_⟩
      intro i hi hi'
      have h := hf.2.2 (i-a) hi (by omega)
      omega
    refine .small (shift v a) (q+a) (StreamShift.continuation hv a) hFirst (by omega) (by omega) ?_ ?_
    · rw [A.adjustedAnchor_translate f v q a hAdjust,add_sub_add_right_eq_sub]
      exact hclock
    · rw [add_sub_add_right_eq_sub]
      exact hround

theorem allow_translate {oneSided : (ℤ → α) → ℤ → Prop} {preliminary : ℤ}
    (hAdjust : ∀ v v' a, A.adjustment (shift v a) (shift v' a) = A.adjustment v v')
    (a : ℤ) (hOne : oneSided (shift f a) (k+a) ↔ oneSided f k)
    (h : allow A J P oneSided d M₀ preliminary D f k e) :
    allow A J P oneSided d M₀ preliminary D (shift f a) (k+a) (e+a) :=
  ⟨by have := h.1; omega, mt hOne.mp h.2.1, h.2.2.translate hAdjust a⟩

end StarHeight.DeepExclusion

namespace StarHeight.Params.EarlyScales

open OAI.GeneralizedStarHeight LocalMarkers StreamShift
open EpisodeCompetition
open scoped Classical

variable {α E : Type*} [Fintype E] [Fintype α] {K r g m : ℕ}
  {C : Compact E K r} {j : E → Fin g} (A : EarlyScales C g m j)

theorem rejects_translate (f : ℤ → α) (k a : ℤ) : A.rejects (shift f a) (k+a) ↔ A.rejects f k := by
  unfold rejects
  apply exists_congr
  intro i
  have h : shift f a = Params.shiftStream f (-a) := by funext i; simp [shift,Params.shiftStream,sub_eq_add_neg]
  rw [h,oneSidedMarkers_translate (a := -a)]
  simp only [add_right_comm k a (A.menu.testOffset i),add_assoc,add_neg_cancel,add_zero]

end StarHeight.Params.EarlyScales
