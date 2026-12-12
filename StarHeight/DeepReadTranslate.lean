module

public import StarHeight.DeepHeadTranslate
public import StarHeight.DeepReceiver

@[expose] public section

namespace StarHeight.DeepTranslate

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint Params
open DeepFilter DeepStop DeepReceiver EpisodeDeep
open scoped Classical

variable {α V ι : Type*} [AddCommGroup V]
variable {A : Parameters α V}

noncomputable def moveObservation (t : ℤ) (O : Observation) : Observation :=
  ⟨O.ending - t, O.mismatch.map (· - t), O.anchors.image (· - t)⟩

@[simp] theorem moveObservation_position (t : ℤ) (O : Observation) :
    (moveObservation t O).position = O.position - t := by
  cases O.mismatch with
  | none => simp [Observation.position, moveObservation, *]
  | some q => simp [Observation.position, moveObservation, *]

private theorem interval_shift (l r t : ℤ) :
    Finset.Icc (l - t) (r - t) = (Finset.Icc l r).image (· - t) := by
  ext j
  simp only [Finset.mem_Icc, Finset.mem_image]
  constructor
  · intro h
    exact ⟨j + t, ⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by omega, by omega⟩

theorem observe_translate (H : A.Covariant) (f v : ℤ → α) (k e t K : ℤ) :
    observe A (shiftStream f t) (shiftStream v t) (k - t) (e - t) K =
      moveObservation t (observe A f v k e K) := by
  have he := mismatch_shift f v k e t
  simp only [observe, he, moveObservation]
  cases hq : mismatch f v k e with
  | none =>
    simp only [Option.map_none, Option.getD_none]
    have hh : ¬ e + A.adjustLength ≤ e := by
      have hd := A.searches.d_ge
      have hL := A.adjustMin
      have hp : 0 < A.adjustLength := (pow_pos (by omega : 0 < A.searches.d) 2).trans_le hL
      omega
    have hh' : ¬ e - t + A.adjustLength ≤ e - t := by omega
    rw [ite_eq_right hh, ite_eq_right hh', show e - t + K = (e + K) - t by ring,
      interval_shift]
  | some q =>
    simp only [Option.map_some, Option.getD_some]
    by_cases h : q + A.adjustLength ≤ e
    · have ht : q - t + A.adjustLength ≤ e - t := by omega
      rw [ite_eq_left h, ite_eq_left ht, adjustedAnchor_shift H, Finset.image_singleton]
    · have ht : ¬ q - t + A.adjustLength ≤ e - t := by omega
      rw [ite_eq_right h, ite_eq_right ht, show q - t + K = (q + K) - t by ring, interval_shift]

private theorem retained_move {C : Scales} {φ : ℤ →+ V} {W : Set V} {P k a q t : ℤ} {γ : Finset ℤ} :
    Retained φ W C.N C.ell C.G C.tolerance C.lag P γ (k - t) (q - t) (a - t) ↔
      Retained φ W C.N C.ell C.G C.tolerance C.lag P γ k q a := by
  simp only [Retained, sub_sub_sub_cancel_right]

theorem retains_translate (C : Scales) (φ : ℤ →+ V) (W : Set V) (P : Positions ι)
    (k t : ℤ) (O : Observation) (i : ι) :
    Retains C φ W P (k - t) (moveObservation t O) i ↔ Retains C φ W P k O i := by
  simp only [Retains, moveObservation_position]
  constructor
  · rintro ⟨a, ha, ht⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    exact ⟨a', ha', retained_move.mp ht⟩
  · rintro ⟨a, ha, ht⟩
    exact ⟨a - t, Finset.mem_image.mpr ⟨a, ha, rfl⟩, retained_move.mpr ht⟩

theorem early_veto_translate (C : Scales) (φ : ℤ →+ V) (W : Set V) (early : Finset ℤ)
    (k t : ℤ) (O : Observation) :
    EarlyVeto C φ W early (k - t) (moveObservation t O) ↔ EarlyVeto C φ W early k O := by
  simp only [EarlyVeto, moveObservation_position]
  constructor
  · rintro ⟨p, hp, a, ha, ht⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    exact ⟨p, hp, a', ha', by simpa only [Retained, sub_sub_sub_cancel_right] using ht⟩
  · rintro ⟨p, hp, a, ha, ht⟩
    exact ⟨p, hp, a - t, Finset.mem_image.mpr ⟨a, ha, rfl⟩, by
      simpa only [Retained, sub_sub_sub_cancel_right] using ht⟩

theorem decodes_translate (C : Scales) (φ : ℤ →+ V) (W : Set V) (P : Positions ι)
    (J : Finset ι) (early : Finset ℤ) (k t : ℤ) (O : Observation) (i : ι) :
    Decodes C φ W P J early (k - t) (moveObservation t O) i ↔ Decodes C φ W P J early k O i := by
  simp only [Decodes, retains_translate, early_veto_translate]

theorem skipped_translate (H : A.Covariant) (f : ℤ → α) (s t : ℤ) :
    SkippedAt A (shiftStream f t) (s - t) ↔ SkippedAt A f s := by
  simp only [SkippedAt, evaluate_shift H, Parameters.Result.translate, exceptional_shift H]

theorem short_absorb_translate (H : A.Covariant) (f : ℤ → α) (s t : ℤ) :
    ShortAbsorb A (shiftStream f t) (s - t) ↔ ShortAbsorb A f s := by
  simp only [ShortAbsorb, evaluate_shift H, Parameters.Result.translate, exceptional_shift H, headFault_shift H]

theorem tailEnd_translate (E : Scale) (base q t : ℤ) :
    tailEnd E (base - t) (q - t) = tailEnd E base q - t := by
  simp only [tailEnd, sub_sub_sub_cancel_right]
  split <;> ring

theorem stops_translate (H : A.Covariant) {f : ℤ → α} {P : Fields} {base G e : ℤ}
    {next : ℤ → Prop} {p : Option ℤ} {kind : Kind} {b : ℤ}
    (S : Stops A f P base G e next p kind b) (t : ℤ) :
    Stops A (shiftStream f t) P (base - t) G (e - t) (fun x => next (x + t))
      (p.map (· - t)) kind (b - t) := by
  cases S with
  | endOfWord he => exact .endOfWord (by simpa only [sub_sub_sub_cancel_right] using he)
  | @tail q hr ht =>
    simp only [Option.map_some]
    rw [← tailEnd_translate]
    exact .tail (by simpa only [sub_sub_sub_cancel_right] using hr)
      (by simpa only [sub_sub_sub_cancel_right] using ht)
  | @middle q b hg hr ht he =>
    exact .middle hg (by simpa only [sub_sub_sub_cancel_right] using hr)
      (by simpa only [sub_sub_sub_cancel_right] using ht)
      (by rw [unmarkedEnd_shift, he]; rfl)
  | @absorb q hl hh hi hs hshort =>
    have he : base - t + A.scale.restartLength = base + A.scale.restartLength - t := by ring
    have he' : (A.evaluate (shiftStream f t) (base - t + A.scale.restartLength)).ending =
        (A.evaluate f (base + A.scale.restartLength)).ending - t := by
      rw [he, evaluate_shift H]
      simp only [Parameters.Result.translate, sub_eq_add_neg]
    simp only [Option.map_some]
    rw [← he']
    refine .absorb (by simpa only [sub_sub_sub_cancel_right] using hl)
      (by simpa only [sub_sub_sub_cancel_right] using hh) (by omega) ?_ ?_
    · rw [he, skipped_translate H]
      exact hs
    · rw [he, sub_sub_sub_cancel_right, short_absorb_translate H]
      exact hshort
  | @nextSender q hl hh hs hn =>
    have he : base - t + A.scale.restartLength = base + A.scale.restartLength - t := by ring
    simp only [Option.map_some]
    rw [← he]
    exact .nextSender (by simpa only [sub_sub_sub_cancel_right] using hl)
      (by simpa only [sub_sub_sub_cancel_right] using hh)
      (by simpa only [he, sub_sub_sub_cancel_right] using hs)
      (by simpa only [he, sub_add_cancel] using hn)

/-- The geometric receiver test only depends on relative positions. -/
theorem receiver_translate (H : A.Covariant) {P : Positions ι} {C : Scales} {J : Finset ι}
    {early : Finset ℤ} {K : ℤ} {shift : ι → ℤ} {legal : (ℤ → α) → ℤ → Prop}
    (L : ∀ u t k, legal u k → legal (shiftStream u t) (k - t))
    {next : ℤ → Prop} {f v : ℤ → α} {k e : ℤ} {mode : Bool} {i : ι} {kind : Kind} {b : ℤ}
    (R : Read A P C J early K shift legal next f v k e mode i kind b) (t : ℤ) :
    Read A P C J early K shift legal (fun z => next (z + t))
      (shiftStream f t) (shiftStream v t) (k - t) (e - t) mode i kind (b - t) := by
  refine ⟨L v t k R.legal_phase, (shortPeriod_shiftStream v t).mpr R.period,
    by have := R.visible; omega, ?_, ?_, ?_, R.actual_end⟩
  · rw [show k - t + C.G = k + C.G - t by ring]
    exact DeepHead.shift_agrees R.continuation t
  · rw [observe_translate H, decodes_translate]
    exact R.index
  · rw [show k - t - P.offset i = k - P.offset i - t by ring, observe_translate H]
    exact stops_translate H R.stopped t

end StarHeight.DeepTranslate
