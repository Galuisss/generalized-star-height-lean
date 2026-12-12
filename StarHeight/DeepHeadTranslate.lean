module

public import StarHeight.DeepTranslate

@[expose] public section

namespace StarHeight.DeepHead

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint Params DeepTranslate

variable {α V : Type*} [AddCommGroup V]
variable {A : Parameters α V}

def moveBase (t : ℤ) (D : BaseData) : BaseData :=
  { D with base := D.base - t }

theorem data_translate (H : A.Covariant) (f v : ℤ → α) (s t : ℤ) (contact : Option ℤ) :
    data A (shiftStream f t) (shiftStream v t) (s - t) (contact.map (· - t)) =
      moveBase t (data A f v s contact) := by
  cases contact with
  | none =>
    simp only [Option.map_none, data_plain, moveBase, normalize_shift H]
  | some u =>
    have h := η_shift (A := A) f u t
    simp only [data, Option.map_some, h, sub_sub_sub_cancel_right]
    cases hη : A.η f u with
    | none => simp [Option.map_none, moveBase, normalize_shift H]
    | some m =>
      simp only [Option.map_some, marked_base_shift f u m t H, sub_sub_sub_cancel_right, moveBase]

theorem contactBase_translate (H : A.Covariant) (f v : ℤ → α) (s t : ℤ) (contact : Option ℤ) :
    contactBase A (shiftStream f t) (shiftStream v t) (s - t) (contact.map (· - t)) =
      (contactBase A f v s contact).map (· - t) := by
  cases contact with
  | none => rfl
  | some h =>
    unfold contactBase
    simp only [Option.map_some]
    have hB := congrArg BaseData.base (data_translate H f v s t (some h))
    exact congrArg some hB

theorem shift_agrees {f v : ℤ → α} {a b : ℤ} (H : AgreesOn f v a b) (t : ℤ) :
    AgreesOn (shiftStream f t) (shiftStream v t) (a - t) (b - t) := by
  intro i hi hi'
  apply H (i + t) <;> omega

theorem near_translate (H : A.Covariant) {v : ℤ → α} {Δ : Set ℤ} {s t : ℤ}
    (h : Near A v Δ s) : Near A (shiftStream v t) Δ (s - t) := by
  obtain ⟨d, hd, h⟩ := h
  refine ⟨d, hd, ?_⟩
  rw [show s - t - d = (s - d) - t by ring, normalize_shift H, h]

/-- Semantic sender tests are unchanged when all physical positions are
rebased to the same finite factor. -/
theorem Sender.translate (H : A.Covariant)
    {f v : ℤ → α} {Δ : Set ℤ} {s I P : ℤ} {contact : Option ℤ} {middle : Bool}
    {legal : (ℤ → α) → ℤ → Prop}
    (L : ∀ u t k, legal u k → legal (shiftStream u t) (k - t))
    (S : Sender A f v legal Δ I s P contact middle) (t : ℤ) :
    Sender A (shiftStream f t) (shiftStream v t) legal Δ I (s - t) P (contact.map (· - t)) middle := by
  have hCenter : A.center (s - t) = A.center s - t := by unfold Parameters.center; ring
  have hBase := congrArg BaseData.base (data_translate H f v s t contact)
  change (data A (shiftStream f t) (shiftStream v t) (s - t) (contact.map (· - t))).base =
    (data A f v s contact).base - t at hBase
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [η_shift, S.no_marker, Option.map_none]
  · rw [headFault_shift H]
    exact S.good_head
  · simp only [hCenter, seed_shift, S.seed, Option.map_some]
  · rw [contact_base_shift H, S.contact_base, contactBase_translate H]
  · intro h hEq
    obtain ⟨h', he, hEq'⟩ := Option.map_eq_some_iff.mp hEq
    change h' - t = h at hEq'
    have hδ := S.displacement h' he
    convert hδ using 1
    omega
  · intro h m hEq hη
    obtain ⟨h', he, hEq'⟩ := Option.map_eq_some_iff.mp hEq
    change h' - t = h at hEq'
    rw [← hEq', η_shift] at hη
    obtain ⟨m', hm, he'⟩ := Option.map_eq_some_iff.mp hη
    change m' - t = m at he'
    rw [show m + A.auxiliary = m' + A.auxiliary - t by omega, adjustment_seed_shift,
      S.auxiliary_agrees h' m' he hm]
    rfl
  · rw [hCenter, hBase, show (data A f v s contact).base - t + P =
      (data A f v s contact).base + P - t by ring]
    exact shift_agrees S.continuation t
  · rw [hBase, show (data A f v s contact).base - t + P =
      (data A f v s contact).base + P - t by ring]
    exact L v t _ S.legal_cut
  · intro he
    obtain ⟨hc, hn, hp⟩ := S.middle_tests he
    refine ⟨by simp [hc], near_translate H hn, ?_⟩
    rw [hBase, show s - t + I = s + I - t by ring, show (data A f v s contact).base - t + P =
      (data A f v s contact).base + P - t by ring]
    exact shift_agrees hp t

end StarHeight.DeepHead
