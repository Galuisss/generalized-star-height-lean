module

public import StarHeight.DeepNormalization
public import StarHeight.DeepHead
public import StarHeight.EpisodeTerminalShift

@[expose] public section

namespace StarHeight.DeepTranslate

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint Params

variable {α V : Type*} [AddCommGroup V]
variable {A : Parameters α V}

private theorem shift_eq (v : ℤ → α) (t : ℤ) :
    shiftStream v t = StreamShift.shift v (-t) := by
  funext x
  change v (x + t) = v (x - -t)
  rw [sub_neg_eq_add]

theorem normalize_shift (H : A.Covariant) (v : ℤ → α) (s t : ℤ) :
    A.normalize (shiftStream v t) (s - t) = A.normalize v s - t := by
  simpa only [shift_eq, ← sub_eq_add_neg] using H.normalize v s (-t)

theorem contact_base_shift (H : A.Covariant) (f : ℤ → α) (s t : ℤ) :
    A.contactBase (shiftStream f t) (s - t) = (A.contactBase f s).map (· - t) := by
  simpa only [shift_eq, ← sub_eq_add_neg] using H.contact f s (-t)

theorem mismatch_shift (f v : ℤ → α) (z b t : ℤ) :
    mismatch (shiftStream f t) (shiftStream v t) (z - t) (b - t) =
      (mismatch f v z b).map (· - t) := by
  simpa only [shift_eq, ← sub_eq_add_neg] using EpisodeTerminal.mismatch_translate f v z b (-t)

theorem η_shift (f : ℤ → α) (s t : ℤ) :
    A.η (shiftStream f t) (s - t) = (A.η f s).map (· - t) := by
  simpa only [shift_eq, ← sub_eq_add_neg] using A.η_translate f s (-t)

theorem seed_shift (f : ℤ → α) (z t : ℤ) :
    A.seed (shiftStream f t) (z - t) = (A.seed f z).map (fun w => shiftStream w t) := by
  simpa only [seed, shift_eq, ← sub_eq_add_neg] using
    EpisodeTerminal.finiteSeed_translate A.searches.seed_square f z (-t)

theorem adjustment_seed_shift (f : ℤ → α) (z t : ℤ) :
    A.adjustmentSeed (shiftStream f t) (z - t) =
      (A.adjustmentSeed f z).map (fun w => shiftStream w t) := by
  simpa only [adjustmentSeed, shift_eq, ← sub_eq_add_neg] using EpisodeTerminal.finiteSeed_translate
    (by exact_mod_cast A.adjustMin : (A.searches.d : ℤ) ^ 2 ≤ A.adjustLength) f z (-t)

theorem adjustedAnchor_shift (H : A.Covariant) (f v : ℤ → α) (z t : ℤ) :
    A.adjustedAnchor (shiftStream f t) (shiftStream v t) (z - t) =
      A.adjustedAnchor f v z - t := by
  simpa only [shift_eq, ← sub_eq_add_neg] using A.adjustedAnchor_translate f v z (-t) H.adjust

theorem headFault_shift (H : A.Covariant) (f : ℤ → α) (s t : ℤ) :
    A.headFault (shiftStream f t) (s - t) ↔ A.headFault f s := by
  simpa only [shift_eq, ← sub_eq_add_neg] using A.headFault_translate H f s (-t)

theorem exceptional_shift (H : A.Covariant) (f : ℤ → α) (s t : ℤ) :
    A.exceptional (shiftStream f t) (s - t) ↔ A.exceptional f s := by
  simpa only [shift_eq, ← sub_eq_add_neg] using A.exceptional_translate H f s (-t)

theorem evaluate_shift (H : A.Covariant) (f : ℤ → α) (s t : ℤ) :
    A.evaluate (shiftStream f t) (s - t) = (A.evaluate f s).translate (-t) := by
  simpa only [shift_eq, ← sub_eq_add_neg] using A.evaluate_translate H f s (-t)

theorem unmarkedEnd_shift (E : Scale) (base q t : ℤ) :
    E.unmarkedEnd (base - t) (q - t) = (E.unmarkedEnd base q).map (· - t) := by
  unfold Scale.unmarkedEnd
  simp only [sub_sub_sub_cancel_right]
  split_ifs <;> simp only [Option.map_some, Option.map_none, Option.some.injEq] <;> ring

theorem marked_base_shift (f : ℤ → α) (s m t : ℤ) (H : A.Covariant) :
    (A.marked (shiftStream f t) (s - t) (m - t)).base = (A.marked f s m).base - t := by
  have hu : A.scale.markedBase (s - t) (m - t) = A.scale.markedBase s m - t := by
    unfold Scale.markedBase
    simp only [sub_sub_sub_cancel_right]
    ring
  have hz : m - t + A.auxiliary = m + A.auxiliary - t := by ring
  simp only [Parameters.marked, hu, hz, adjustment_seed_shift]
  cases A.adjustmentSeed f (m + A.auxiliary) <;> simp [normalize_shift H]

end StarHeight.DeepTranslate
