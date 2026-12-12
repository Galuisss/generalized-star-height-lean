module

public import StarHeight.EpisodeEarlyProgram
public import StarHeight.EpisodeEarlyLocality

@[expose] public section

namespace StarHeight.EarlyPlan.Program

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers RightRegular
open EpisodeOuter EpisodeTerminal EpisodeTerminal.Parameters EarlyState EpisodeEndpoint
open scoped Classical

variable {α M W : Type*} [Monoid M] [Fintype M] [AddCommGroup W] {g K r d N l B : ℕ} [NeZero l]
  (P : Program α W M g K r d N) (S : Sources α l B)
  (C : ClockTests (Tag M l B) W) (β : (Fin l → Entry M) → V M)

set_option maxHeartbeats 650000 in
/-- The standard completion at the reference of a marked exception is a
restart, so its correction at the common point vanishes. -/
theorem marked_contact_rho_zero {f : ℤ → α} {s h : ℤ}
    (hContact : P.contactOrigin f s = some h) (hMarked : MarkedException P.E f s h)
    (hStd : ∀ v a, P.E.normalize v (P.E.normalize v a) = P.E.normalize v a)
    (hVis : ∀ a, P.E.searches.Visible a (a+P.E.scale.restartLength-19*P.E.scale.width) (P.E.center a)) :
    rho (S.plan P.T P.E) P.T P.E C β f h = 0 := by
  let E := P.E
  have H : E.Bounds := P.geometry.bounds
  obtain ⟨hHF,hnear,_⟩ := P.contactOrigin_spec hContact
  obtain ⟨hEx,hHead,hηs,hMark,q,hQ,hLate⟩ := hMarked
  have hGap : |h-s|+E.normalizationBound ≤ E.scale.width := by
    have hh : P.S.H+E.normalizationBound ≤ E.scale.width := P.geometry.near
    omega
  have hW : (E.searches.B-1)*E.searches.S ≤ 2*E.searches.d := P.geometry.sweep
  cases hm : E.η f h with
  | none => exact (hMark hm).elim
  | some m =>
    obtain ⟨ha,hb⟩ := Scheme.MatchBounds.space P.S P.A P.geometry (f := f) hnear hm
    obtain ⟨_,_,v,hSeed,hAux⟩ := EarlyEnds.same_marked_exception H hW ⟨hEx,hHead⟩ hm hQ hLate hGap ha hb
    obtain ⟨q',b,hNext,hEnd,hEq,_,_⟩ := DeepKeep.unmarked_regular_data hηs hSeed hEx.1
    obtain rfl := Option.some.inj (hQ.symm.trans hEq)
    let a := E.headBase f h
    have hBase : a = E.normalize v (E.scale.markedBase h m) := by
      change E.headBase f h = _
      simp [headBase,hm,hAux]
    have hHeadBase : a = (E.marked f h m).base := EarlyEnds.headBase_marked hm
    have hSpace : m+E.auxiliary+E.adjustLength ≤ s-E.normalizationBound+E.scale.restartLength-23*E.scale.width := hb
    have hCenter : E.center s ≤ m+E.auxiliary := ha
    have hNorm : E.normalize v s ≤ s := (H.normalization v s).2
    have hUpper : q-E.normalize v s < E.scale.restartLength-19*E.scale.width := DeepKeep.regular_distance_upper H hEnd
    have hπ := H.width_pos E
    have hU : 0 ≤ E.normalizationBound := H.bound_nonneg
    have hLow : h-3*E.scale.width-E.normalizationBound ≤ a := (E.headBase_bounds H f h).1
    change E.scale.restartLength-19*E.scale.width ≤ q-a at hLate
    have hQlate := hLate
    have hDist := abs_le.mp (show |h-s| ≤ E.scale.width-E.normalizationBound by omega)
    have hAQ : m+E.auxiliary ≤ q := by omega
    have hStop : q < a+E.scale.stop := by unfold Scale.stop; omega
    obtain ⟨hDiff,_,hFirst⟩ := (mismatch_found hNext).1
    have hMatch : E.nextMismatch f v (m+E.auxiliary) a = some q :=
      MarkerSearch.search_some.mpr ⟨⟨hDiff,hAQ,fun i hi hi' => hFirst i hi (hCenter.trans hi')⟩,by omega⟩
    have hResult : (E.evaluate f h).seed = some v ∧ (E.evaluate f h).base = a ∧
        (E.evaluate f h).disagreement = some q := by
      rw [E.evaluate_marked hm]
      have he : E.normalize v (E.scale.markedBase h m) = a := hBase.symm
      simp only [marked,hAux,Option.map_some,Option.getD_some,Option.bind_some,he,hMatch,and_self]
    have hV := CanonicalEpisodes.Parameters.Visible.mono E.searches (hVis a) le_rfl (by omega :
      a+E.scale.restartLength-19*E.scale.width ≤ q)
    have hFixed : E.normalize v a = a := hBase ▸ hStd v (E.scale.markedBase h m)
    have hZero := completedCorrection_late (S := S) (T := P.T) (C := C) (β := β) H hV
      (E.adjustmentSeed_spec.mp hAux).1 hFixed hDiff hQlate
    change rho (S.plan P.T E) P.T E C β f h = 0
    dsimp only [rho]
    rw [hResult.1,hResult.2.1,hResult.2.2]
    dsimp only
    split_ifs
    · exact hZero
    · rfl

omit [NeZero l] in
/-- The exceptional origin uses the large-marker anchor and its clock is good. -/
theorem marked_contact_clock {f : ℤ → α} {s h : ℤ}
    (hContact : P.contactOrigin f s = some h) (hMarked : MarkedException P.E f s h)
    (hWide : (P.E.searches.B-1)*P.E.searches.S+P.S.H ≤ 2*P.E.searches.d)
    (hLag : S.lag = P.E.lag) :
    P.E.clock ((P.E.evaluate f s).anchor-(S.plan P.T P.E).referenceOrigin s) ∉ P.E.badClock := by
  let E := P.E
  obtain ⟨_,hnear,_⟩ := P.contactOrigin_spec hContact
  obtain ⟨hex,hhead,hη,hmark,_,_,_⟩ := hMarked
  have hζ := DeepKeep.marked_contact_has_large hWide hnear hmark
  cases hz : E.ζ f s with
  | none => exact (hζ hz).elim
  | some z =>
    obtain ⟨v,hv,hEval⟩ := E.evaluate_unmarked hη
    obtain ⟨q,b,hq,hb,_,_,_⟩ := DeepKeep.unmarked_regular_data hη hv hex.1
    change E.nextMismatch f v (E.center s) (E.normalize v s) = some q at hq
    change E.scale.unmarkedEnd (E.normalize v s) q = some b at hb
    have hAnchor : (E.evaluate f s).anchor = z := by simp [hEval,unmarked,hq,hb,hz]
    have hlag : (S.plan P.T E).referenceOrigin s = s+E.lag := congrArg (s+·) hLag
    rw [hAnchor,hlag]
    exact fun hbad => hhead (.inr (.inr (.inr ⟨z,hz,hbad⟩)))

end StarHeight.EarlyPlan.Program
