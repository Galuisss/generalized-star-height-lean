module

public import StarHeight.AdvancedHead

@[expose] public section

namespace StarHeight.EarlyPlan.Program

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint EarlyEnds
open scoped Classical

variable {α M W : Type*} [Monoid M] [Fintype M] [AddCommGroup W] {g K r d N : ℕ}
  (P : Program α W M g K r d N)

def markedContact (f : ℤ → α) (u : ℤ) : Prop :=
  ∃ k t m, P.S.contact P.A f u = some (k,t) ∧ P.E.η f t = some m

theorem markedContact_deleted {f : ℤ → α} {t q : ℤ}
    (hQ : (P.E.evaluate f t).disagreement = some q)
    (hGate : ∀ k h m, P.S.contact P.A f t = some (k,h) → P.E.η f h = some m →
      P.E.scale.restartLength-19*P.E.scale.width ≤ q-P.E.headBase f h) :
    P.markedContact f t ↔ P.S.deleted P.A f t := by
  constructor
  · rintro ⟨k,h,m,hc,hm⟩
    exact ⟨k,h,m,q,hc,hm,hQ,hGate k h m hc hm⟩
  · rintro ⟨k,h,m,_,hc,hm,_,_⟩
    exact ⟨k,h,m,hc,hm⟩

theorem advanced_clock_good_iff {f v : ℤ → α} {t s rQ δ : ℤ} (fShift : ℤ)
    (hAdjust : P.E.adjustedAnchor f v (P.E.normalize v s+rQ) = P.E.normalize v s+rQ+δ)
    (hNorm : P.E.clock (P.E.normalize v s-s) = 0)
    (ht : t=s+fShift) :
    P.E.clock (P.E.adjustedAnchor f v (P.E.normalize v s+rQ)-(t+P.E.lag)) ∈ P.E.badClock ↔
    P.E.clock (rQ-fShift+δ-P.E.lag) ∈ P.E.badClock := by
  rw [hAdjust,ht,show P.E.normalize v s+rQ+δ-(s+fShift+P.E.lag) =
    (P.E.normalize v s-s)+(rQ-fShift+δ-P.E.lag) by ring,map_add,hNorm,zero_add]

set_option maxHeartbeats 700000 in
/-- The reconstructed vote coincides with secondary eligibility for the
advanced disagreement. The gate hypothesis removes every marked contact. -/
theorem advanced_secondary (R : AdvancedRow r) {f v : ℤ → α} {t q : ℤ}
    (hHead : R.headFault = true ↔ P.E.headFault f t)
    (hSmall : R.smallMarker = true ↔ P.E.η f t ≠ none)
    (hLarge : R.largeMarker = true ↔ P.E.ζ f t ≠ none)
    (hMarked : R.contactMarked = true ↔ P.markedContact f t)
    (hPhase : R.standard = decide (P.E.normalize v t=t))
    (hSeed : P.E.η f t = none → P.E.seed f (P.E.center t) = some v)
    (hFirst : P.E.η f t = none → MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center t) q)
    (hGate : ∀ k h m, P.S.contact P.A f t = some (k,h) → P.E.η f h = some m →
      P.E.scale.restartLength-19*P.E.scale.width ≤ q-P.E.headBase f h) :
    R.secondary P.E.scale P.E.span P.E.normalizationBound
      (P.E.clock (P.E.adjustedAnchor f v q-(t+P.E.lag)) ∈ P.E.badClock) (q-P.E.normalize v t) ↔
    P.S.candidate P.A f t := by
  have hh : R.headFault = false ↔ ¬ P.E.headFault f t := Bool.eq_false_iff.trans (not_congr hHead)
  have hm : R.smallMarker = false ↔ P.E.η f t = none := Bool.eq_false_iff.trans ((not_congr hSmall).trans not_not)
  have hl : R.largeMarker = false ↔ P.E.ζ f t = none := Bool.eq_false_iff.trans ((not_congr hLarge).trans not_not)
  have hd : R.contactMarked = false ↔ ¬P.markedContact f t := Bool.eq_false_iff.trans (not_congr hMarked)
  unfold AdvancedRow.secondary Scheme.candidate
  rw [hh,hm,hl,hd,hPhase]
  change _ ↔ Secondary P.E f t ∧ _
  by_cases hn : P.E.headFault f t
  · simp [hn,Secondary]
  · simp only [hn,not_false_eq_true,true_and]
    cases hη : P.E.η f t with
    | some m =>
      simp only [reduceCtorEq,false_and,false_iff]
      intro h
      have hw : (P.E.searches.B-1)*P.E.searches.S ≤ 2*P.E.searches.d := P.geometry.sweep
      have := EarlyEnds.no_marker hw (Or.inr h.1.1) hn
      rw [hη] at this
      contradiction
    | none =>
      simp only [true_and]
      have hv := hSeed hη
      have he : P.E.evaluate f t = P.E.unmarked f t v := by simp [evaluate,hη,hv]
      let a := P.E.normalize v t
      let z := q-a
      have hp : 0 < P.E.scale.width := P.geometry.bounds.width_pos
      have hLower : P.E.scale.lower (z%P.E.scale.modulus) < P.E.scale.upper (z%P.E.scale.modulus) := by
        unfold Scale.lower Scale.upper
        omega
      have hNext : P.E.nextMismatch f v (P.E.center t) a = if z < P.E.scale.stop then some q else none := by
        unfold nextMismatch
        rw [DeepCross.first_mismatch_from_disagreement (hFirst hη)]
        have h : q < a+P.E.scale.stop ↔ z < P.E.scale.stop := by dsimp [z]; omega
        by_cases hs : z < P.E.scale.stop
        · simp only [hs,h.mpr hs,ite_true]
        · simp only [hs,mt h.mp hs,ite_false]
      by_cases hStop : z < P.E.scale.stop
      · rw [ite_eq_left hStop] at hNext
        by_cases hUpper : z < P.E.scale.upper (z%P.E.scale.modulus)
        · have hEnd : ∃ b, P.E.scale.unmarkedEnd a q = some b := by
            dsimp only [Scale.unmarkedEnd]
            split
            · exact ⟨_,rfl⟩
            · exact ⟨_,rfl⟩
          obtain ⟨b,hb⟩ := hEnd
          have hr : (P.E.evaluate f t).regular = true := by simp [he,unmarked,hNext,hb,a]
          have hQ : (P.E.evaluate f t).disagreement = some q := by simp [he,unmarked,hNext,hb,a]
          have hf : (P.E.evaluate f t).endFault =
              P.E.scale.ordinaryFault P.E.span P.E.normalizationBound (decide (a=t)) z := by
            simp [he,unmarked,hNext,hb,a,z]
          have hAnchor : (P.E.evaluate f t).anchor = (P.E.ζ f t).getD (P.E.adjustedAnchor f v q) := by
            simp [he,unmarked,hNext,hb,a]
          have hMarkEq := P.markedContact_deleted hQ hGate
          dsimp only [Secondary,Parameters.exceptional]
          rw [hr,hAnchor,hf,←hMarkEq]
          cases hz : P.E.ζ f t with
          | none => simp [hn,hUpper,z,a,hStop]
          | some m =>
            have hClock : P.E.clock (m-(t+P.E.lag)) ∉ P.E.badClock := fun hb =>
              hn (.inr (.inr (.inr ⟨m,hz,hb⟩)))
            have hClock' : P.E.clock m - (P.E.clock t+P.E.clock P.E.lag) ∉ P.E.badClock := by simpa using hClock
            simp [hn,hUpper,z,a,hStop,hClock']
        · have hb : P.E.scale.unmarkedEnd a q = none := by
            dsimp only [Scale.unmarkedEnd]
            have h : ¬ z < P.E.scale.lower (z%P.E.scale.modulus) := by omega
            rw [ite_eq_right h,ite_eq_right hUpper]
          simp [Secondary,Parameters.exceptional,he,unmarked,hNext,hb,restart,a,z,hUpper]
      · rw [ite_eq_right hStop] at hNext
        simp [Secondary,Parameters.exceptional,he,unmarked,hNext,restart,a,z,hStop]

end StarHeight.EarlyPlan.Program
