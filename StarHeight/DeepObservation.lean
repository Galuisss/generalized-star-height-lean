module

public import StarHeight.DeepPhysicalCoverage

@[expose] public section

namespace StarHeight.DeepFilter

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeTerminal EpisodeTerminal.Parameters DeepStop

variable {α V ι : Type*} [AddCommGroup V] {A : Parameters α V}
variable {f v : ℤ → α} {k e q K : ℤ}

/-- All candidate adjustments at a fixed first disagreement or physical
word end, before the receiving window has been chosen. -/
noncomputable def wideObservation (q K : ℤ) : Observation :=
  ⟨q, none, Finset.Icc q (q+K)⟩

@[simp] theorem wideObservation_position (q K : ℤ) : (wideObservation q K).position = q := rfl

theorem wideObservation_anchors {a q K : ℤ} (h : a ∈ (wideObservation q K).anchors) :
    0 ≤ a - q ∧ a - q ≤ K := by
  have := Finset.mem_Icc.mp h
  omega

theorem mem_wideObservation_anchors {a q K : ℤ} (h : 0 ≤ a-q ∧ a-q ≤ K) :
    a ∈ (wideObservation q K).anchors :=
  Finset.mem_Icc.mpr ⟨by omega, by omega⟩

theorem observe_subset_wide (hPosition : (observe A f v k e K).position = q)
    (hBound : 0 ≤ A.adjustedAnchor f v q - q ∧ A.adjustedAnchor f v q - q ≤ K) :
    (observe A f v k e K).anchors ⊆ (wideObservation q K).anchors := by
  let p := (mismatch f v k e).getD e
  change p = q at hPosition
  change (if p + A.adjustLength ≤ e then {A.adjustedAnchor f v p} else Finset.Icc p (p+K)) ⊆ _
  rw [hPosition]
  intro a ha
  split at ha
  · obtain rfl := Finset.mem_singleton.mp ha
    exact mem_wideObservation_anchors hBound
  · exact ha

theorem decoded_observe_of_wide {P : Positions ι} {C : Scales} {J : Finset ι}
    {early : Finset ℤ} {i : ι} {cut : ℤ}
    (hPosition : (observe A f v k e K).position = q)
    (hBound : 0 ≤ A.adjustedAnchor f v q - q ∧ A.adjustedAnchor f v q - q ≤ K)
    (hRetain : Retains C A.clock A.badClock P cut (observe A f v k e K) i)
    (hWide : Decodes C A.clock A.badClock P J early cut (wideObservation q K) i) :
    Decodes C A.clock A.badClock P J early cut (observe A f v k e K) i :=
  decodes_reduce_anchors (O := observe A f v k e K) (O' := wideObservation q K)
    hPosition (observe_subset_wide hPosition hBound) hRetain hWide


theorem observe_uninterrupted (h : mismatch f v k e = none) :
    observe A f v k e K = wideObservation e K := by
  have hPos : 0 < A.adjustLength :=
    (pow_pos (by have := A.searches.d_ge; omega : 0 < A.searches.d) 2).trans_le A.adjustMin
  have hNo : ¬e + A.adjustLength ≤ e := by omega
  simp only [observe,h,Option.getD_none,ite_eq_right hNo,wideObservation]

end StarHeight.DeepFilter
