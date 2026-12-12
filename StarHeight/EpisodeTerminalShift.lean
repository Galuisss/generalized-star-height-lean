module

public import StarHeight.EpisodeTerminal
public import OAI.Computability.StarHeight.Translation

@[expose] public section

namespace StarHeight
namespace EpisodeTerminal

open OAI.GeneralizedStarHeight LocalMarkers StreamShift EpisodeEndpoint
open scoped Classical

variable {α W : Type*} [AddCommGroup W] (E : Parameters α W)

theorem finiteSeed_translate {d K : ℕ} (hK : (d:ℤ)^2 ≤ K)
    (f : ℤ → α) (z a : ℤ) :
    Parameters.finiteSeed d K (shift f a) (z+a) =
      (Parameters.finiteSeed d K f z).map (fun v => shift v a) := by
  cases hf : Parameters.finiteSeed d K f z with
  | some v =>
    exact (Parameters.finiteSeed_spec hK).mpr (continuation ((Parameters.finiteSeed_spec hK).mp hf) a)
  | none =>
    cases hh : Parameters.finiteSeed d K (shift f a) (z+a) with
    | none => rfl
    | some v =>
      have h := continuation ((Parameters.finiteSeed_spec hK).mp hh) (-a)
      have he : shift (shift f a) (-a) = f := by funext i; simp [shift]
      rw [he, add_assoc, add_neg_cancel, add_zero] at h
      have hc := (Parameters.finiteSeed_spec hK).mpr h
      rw [hf] at hc
      cases hc

theorem Parameters.η_translate (f : ℤ → α) (s a : ℤ) :
    E.η (shift f a) (s+a) = (E.η f s).map (fun q => q+a) := by
  unfold Parameters.η CanonicalEpisodes.Parameters.small
  rw [show E.center (s+a)=E.center s+a by unfold Parameters.center; ring]
  exact end_search a (markers E.searches.rule f a) E.searches.B_pos E.searches.S_nonneg _ _

theorem Parameters.ζ_translate (f : ℤ → α) (s a : ℤ) :
    E.ζ (shift f a) (s+a) = (E.ζ f s).map (fun q => q+a) := by
  unfold Parameters.ζ CanonicalEpisodes.Parameters.large
  rw [show E.center (s+a)=E.center s+a by unfold Parameters.center; ring]
  exact end_search a (markers E.searches.rule f a) E.searches.B_pos E.searches.S_nonneg _ _

theorem mismatch_translate (f v : ℤ → α) (z l a : ℤ) :
    Parameters.mismatch (shift f a) (shift v a) (z+a) (l+a) =
      (Parameters.mismatch f v z l).map (fun q => q+a) := by
  unfold Parameters.mismatch
  rw [show l+a-1 = (l-1)+a by ring]
  exact marker_search (S := {x | f x ≠ v x}) (S' := {x | shift f a x ≠ shift v a x})
    a (fun x => Iff.rfl) z (l-1)

theorem Parameters.nextMismatch_translate (f v : ℤ → α) (z base a : ℤ) :
    E.nextMismatch (shift f a) (shift v a) (z+a) (base+a) =
      (E.nextMismatch f v z base).map (fun q => q+a) := by
  unfold Parameters.nextMismatch
  rw [add_right_comm base a E.scale.stop]
  exact mismatch_translate f v z (base+E.scale.stop) a

theorem Parameters.adjustedAnchor_translate (f v : ℤ → α) (q a : ℤ)
    (h : ∀ v v' a, E.adjustment (shift v a) (shift v' a) = E.adjustment v v') :
    E.adjustedAnchor (shift f a) (shift v a) (q+a) = E.adjustedAnchor f v q + a := by
  have he := finiteSeed_translate (by exact_mod_cast E.adjustMin : (E.searches.d:ℤ)^2 ≤ E.adjustLength) f q a
  change E.adjustmentSeed (shift f a) (q+a) = (E.adjustmentSeed f q).map _ at he
  unfold Parameters.adjustedAnchor
  rw [he]
  cases hh : E.adjustmentSeed f q with
  | none => rfl
  | some w => simp [h]; ring

private theorem marked_end_translate (S : Scale) (base a : ℤ) (q : Option ℤ) :
    S.markedEnd (base+a) (q.map (·+a)) = S.markedEnd base q + a := by
  cases q with
  | none => simp [Scale.markedEnd]; ring
  | some q =>
    unfold Scale.markedEnd
    simp only [Option.map_some, add_sub_add_right_eq_sub]
    split_ifs <;> ring

private theorem unmarked_end_translate (S : Scale) (base q a : ℤ) :
    S.unmarkedEnd (base+a) (q+a) = (S.unmarkedEnd base q).map (·+a) := by
  unfold Scale.unmarkedEnd
  simp only [add_sub_add_right_eq_sub]
  split_ifs <;> simp only [Option.map_some, Option.map_none, Option.some.injEq] <;> ring

private theorem marked_read_translate (f : ℤ → α) (s m a : ℤ)
    (hnorm : ∀ v s a, E.normalize (shift v a) (s+a) = E.normalize v s+a) :
    ((E.marked (shift f a) (s+a) (m+a)).anchor, (E.marked (shift f a) (s+a) (m+a)).ending) =
      ((E.marked f s m).anchor+a, (E.marked f s m).ending+a) := by
  unfold Parameters.marked
  dsimp only
  have he := finiteSeed_translate (by exact_mod_cast E.adjustMin : (E.searches.d:ℤ)^2 ≤ E.adjustLength)
    f (m+E.auxiliary) a
  change E.adjustmentSeed (shift f a) (m+E.auxiliary+a) = (E.adjustmentSeed f (m+E.auxiliary)).map _ at he
  rw [←add_right_comm m a E.auxiliary] at he
  have hbase : E.scale.markedBase (s+a) (m+a) = E.scale.markedBase s m+a := by
    unfold Scale.markedBase
    simp only [add_sub_add_right_eq_sub]
    ring
  rw [he,hbase,E.ζ_translate]
  have hAnchor : ((E.ζ f s).map (·+a)).getD (m+a) = (E.ζ f s).getD m+a := by
    cases E.ζ f s <;> rfl
  rw [hAnchor]
  cases E.adjustmentSeed f (m+E.auxiliary) with
  | none =>
    simp only [Option.map_none, Option.getD_none, Option.bind_none]
    have hh := marked_end_translate E.scale (E.scale.markedBase s m) a none
    simpa only [Option.map_none] using congrArg (fun x => ((E.ζ f s).getD m+a, x)) hh
  | some v =>
    simp only [Option.map_some, Option.getD_some, Option.bind_some]
    rw [hnorm, add_right_comm m a E.auxiliary, E.nextMismatch_translate, marked_end_translate]

/-- Shifting every physical letter shifts only the absolute anchor and end of the
regular suffix test. -/
theorem Parameters.regularRead_translate (f : ℤ → α) (s a : ℤ)
    (hnorm : ∀ v s a, E.normalize (shift v a) (s+a) = E.normalize v s+a)
    (hadj : ∀ v v' a, E.adjustment (shift v a) (shift v' a) = E.adjustment v v') :
    E.regularRead (shift f a) (s+a) =
      (E.regularRead f s).map (fun p => (p.1+a,p.2+a)) := by
  unfold Parameters.regularRead
  rw [E.η_translate]
  cases E.η f s with
  | some m =>
    simp only [Option.map_some, Option.some.injEq]
    exact marked_read_translate E f s m a hnorm
  | none =>
    simp only [Option.map_none]
    have hs := finiteSeed_translate E.searches.seed_square f (E.center s) a
    change E.seed (shift f a) (E.center s+a) = (E.seed f (E.center s)).map _ at hs
    have hcent : E.center (s+a)=E.center s+a := by unfold Parameters.center; ring
    rw [hcent, hs]
    cases E.seed f (E.center s) with
    | none => rfl
    | some v =>
      simp only [Option.map_some, Option.bind_some]
      rw [hnorm, E.nextMismatch_translate]
      cases E.nextMismatch f v (E.center s) (E.normalize v s) with
      | none => rfl
      | some q =>
        simp only [Option.map_some, Option.bind_some]
        rw [unmarked_end_translate, E.ζ_translate, E.adjustedAnchor_translate f v q a hadj]
        have hAnchor : ((E.ζ f s).map (·+a)).getD (E.adjustedAnchor f v q+a) =
            (E.ζ f s).getD (E.adjustedAnchor f v q)+a := by cases E.ζ f s <;> rfl
        rw [hAnchor]
        cases E.scale.unmarkedEnd (E.normalize v s) q <;> rfl


structure Parameters.Covariant (E : Parameters α W) : Prop where
  normalize : ∀ v s a, E.normalize (shift v a) (s+a) = E.normalize v s+a
  adjust : ∀ v v' a, E.adjustment (shift v a) (shift v' a) = E.adjustment v v'
  localFault : ∀ f t a, E.localFault (shift f a) (t+a) ↔ E.localFault f t
  contact : ∀ f s a, E.contactBase (shift f a) (s+a) = (E.contactBase f s).map (·+a)

theorem Parameters.headFault_translate (H : E.Covariant) (f : ℤ → α) (s a : ℤ) :
    E.headFault (shift f a) (s+a) ↔ E.headFault f s := by
  have hCent : E.center (s+a)=E.center s+a := by unfold Parameters.center; ring
  have hZ : E.terminalUnstable (shift f a) (s+a) ↔ E.terminalUnstable f s := by
    unfold Parameters.terminalUnstable
    rw [hCent]
    exact or_congr
      (StreamShift.unstable a (markers E.searches.rule f a) E.searches.B_pos E.searches.S_nonneg _ _ _)
      (StreamShift.unstable a (markers E.searches.rule f a) E.searches.B_pos E.searches.S_nonneg _ _ _)
  have hR : E.markerRoundingFault (shift f a) (s+a) ↔ E.markerRoundingFault f s := by
    unfold Parameters.markerRoundingFault
    rw [E.η_translate]
    cases E.η f s <;> simp [add_sub_add_right_eq_sub]
  have hMark : (∃ m, E.ζ (shift f a) (s+a) = some m ∧
      E.clock (m-(s+a+E.lag)) ∈ E.badClock) ↔
      (∃ m, E.ζ f s = some m ∧ E.clock (m-(s+E.lag)) ∈ E.badClock) := by
    rw [E.ζ_translate]
    cases E.ζ f s with
    | none => simp
    | some m =>
      simp only [Option.map_some,Option.some.injEq,exists_eq_left']
      rw [show m+a-(s+a+E.lag)=m-(s+E.lag) by ring]
  unfold Parameters.headFault
  rw [hZ,hR,hMark,add_right_comm s a E.lag,H.localFault]

def Parameters.Result.translate (R : Parameters.Result α) (a : ℤ) : Parameters.Result α :=
  ⟨R.regular, R.reference.map (·+a),R.seed.map (fun v => shift v a),R.base+a,
    R.disagreement.map (·+a),R.anchor+a,R.ending+a,R.endFault⟩

private theorem marked_result_translate (H : E.Covariant) (f : ℤ → α) (s m a : ℤ) :
    E.marked (shift f a) (s+a) (m+a) = (E.marked f s m).translate a := by
  have hSeed := finiteSeed_translate (by exact_mod_cast E.adjustMin : (E.searches.d:ℤ)^2 ≤ E.adjustLength)
    f (m+E.auxiliary) a
  change E.adjustmentSeed (shift f a) (m+E.auxiliary+a) =
      (E.adjustmentSeed f (m+E.auxiliary)).map _ at hSeed
  rw [← add_right_comm m a E.auxiliary] at hSeed
  have hbase : E.scale.markedBase (s+a) (m+a) = E.scale.markedBase s m+a := by
    unfold Scale.markedBase
    simp only [add_sub_add_right_eq_sub]
    ring
  have hAnchor : ((E.ζ f s).map (·+a)).getD (m+a) = (E.ζ f s).getD m+a := by
    cases E.ζ f s <;> rfl
  unfold Parameters.marked Parameters.Result.translate
  dsimp only
  rw [hSeed,hbase,E.ζ_translate,hAnchor]
  cases E.adjustmentSeed f (m+E.auxiliary) with
  | none =>
    simp only [Option.map_none,Option.map_some,Option.getD_none,Option.bind_none]
    have hh := marked_end_translate E.scale (E.scale.markedBase s m) a none
    rw [Option.map_none] at hh
    rw [hh]
  | some v =>
    simp only [Option.map_some,Option.getD_some,Option.bind_some]
    rw [H.normalize, add_right_comm m a E.auxiliary, E.nextMismatch_translate, marked_end_translate]

private theorem restart_end_translate (S : Scale) (base a : ℤ) (q : Option ℤ) :
    S.restartEnd (base+a) (q.map (·+a)) = S.restartEnd base q + a := by
  cases q with
  | none => simp [Scale.restartEnd]; ring
  | some q =>
    simp only [Scale.restartEnd,Option.map_some,add_sub_add_right_eq_sub]
    split_ifs <;> ring

private theorem restart_result_translate (H : E.Covariant) (f v : ℤ → α) (s base a : ℤ) :
    E.restart (shift f a) (s+a) (shift v a) (base+a) =
      (E.restart f s v base).translate a := by
  have hCent : E.center (s+a)=E.center s+a := by unfold Parameters.center; ring
  have hBase :
      (if E.headFault (shift f a) (s+a) then base+a
        else (E.contactBase (shift f a) (s+a)).getD (base+a)) =
        (if E.headFault f s then base else (E.contactBase f s).getD base)+a := by
    rw [E.headFault_translate H, H.contact]
    split_ifs
    · rfl
    · cases E.contactBase f s <;> rfl
  unfold Parameters.restart Parameters.Result.translate
  dsimp only
  rw [hBase,hCent,E.nextMismatch_translate,restart_end_translate]
  rfl

private theorem unmarked_result_translate (H : E.Covariant) (f v : ℤ → α) (s a : ℤ) :
    E.unmarked (shift f a) (s+a) (shift v a) = (E.unmarked f s v).translate a := by
  have hCent : E.center (s+a)=E.center s+a := by unfold Parameters.center; ring
  unfold Parameters.unmarked
  dsimp only
  rw [H.normalize,hCent,E.nextMismatch_translate]
  cases E.nextMismatch f v (E.center s) (E.normalize v s) with
  | none => exact restart_result_translate E H f v s (E.normalize v s) a
  | some q =>
    simp only [Option.map_some]
    rw [unmarked_end_translate]
    cases E.scale.unmarkedEnd (E.normalize v s) q with
    | none => exact restart_result_translate E H f v s (E.normalize v s) a
    | some b =>
      simp only [Option.map_some,Parameters.Result.translate,E.ζ_translate,
        E.adjustedAnchor_translate f v q a H.adjust,add_sub_add_right_eq_sub,
        add_right_cancel_iff]
      cases E.ζ f s <;> rfl

/-- Physical translation of an input stream transports the complete episode decision. -/
theorem Parameters.evaluate_translate (H : E.Covariant) (f : ℤ → α) (s a : ℤ) :
    E.evaluate (shift f a) (s+a) = (E.evaluate f s).translate a := by
  unfold Parameters.evaluate
  rw [E.η_translate]
  cases E.η f s with
  | some m => exact marked_result_translate E H f s m a
  | none =>
    have hs := finiteSeed_translate E.searches.seed_square f (E.center s) a
    change E.seed (shift f a) (E.center s+a) = (E.seed f (E.center s)).map _ at hs
    have hcent : E.center (s+a)=E.center s+a := by unfold Parameters.center; ring
    rw [hcent,hs]
    cases E.seed f (E.center s) with
    | none =>
      simp only [Option.map_none,Parameters.Result.translate]
      congr 1
      ring
    | some v => exact unmarked_result_translate E H f v s a

theorem Parameters.exceptional_translate (H : E.Covariant) (f : ℤ → α) (s a : ℤ) :
    E.exceptional (shift f a) (s+a) ↔ E.exceptional f s := by
  unfold Parameters.exceptional
  dsimp only
  rw [E.evaluate_translate H,E.headFault_translate H]
  simp only [Parameters.Result.translate]
  rw [show (E.evaluate f s).anchor+a-(s+a+E.lag) = (E.evaluate f s).anchor-(s+E.lag) by ring]

end EpisodeTerminal
end StarHeight
