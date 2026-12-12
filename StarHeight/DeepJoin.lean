module

public import StarHeight.DeepActual
public import StarHeight.DeepExclusion

@[expose] public section

namespace StarHeight.DeepJoin

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeDeep EpisodeTerminal EpisodeTerminal.Parameters
open DeepStop DeepTracking DeepHead DeepCross

variable {α V : Type*} [AddCommGroup V]
variable {A : Parameters α V} {f v u : ℤ → α} {s q : ℤ}

/-- A receiver starting after a verified pure prefix sees the same first
disagreement as the sender's original seed. -/
theorem firstAfter_cut {c k : ℤ}
    (h : MarkerSearch.FirstAfter {i | f i ≠ v i} c q)
    (hk : c ≤ k) (hPure : AgreesOn f v c k) :
    MarkerSearch.FirstAfter {i | f i ≠ v i} k q := by
  have hq : k ≤ q := by
    by_contra! hn
    exact h.1 (hPure q h.2.1 hn)
  exact ⟨h.1, hq, fun i hi hi' => h.2.2 i hi (hk.trans hi')⟩

/-- A candidate padding block or deep receiver after the first sender
must follow its actual template and phase. -/
theorem initial_boundary_agrees (HB : A.Bounds)
    {offset I D n bound : ℤ} {Δ : Set ℤ} {legal : (ℤ → α) → ℤ → Prop}
    {contact : Option ℤ} {middle : Bool}
    (H : Sender A f v legal Δ I s offset contact middle)
    (hSkip : SkippedAt A f s)
    (hCandidate : ShortPeriod A.searches.d u)
    (hSeen : AgreesOn f u ((data A f v s contact).base + offset)
      ((data A f v s contact).base + offset + 2 * (A.adjustLength : ℤ)))
    (hCenter : A.center s ≤ (data A f v s contact).base + offset)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q)
    (hBaseSmall : (data A f v s contact).base - A.normalize v s ≤ A.scale.width)
    (hWindow : 100 * offset < 30 * A.scale.restartLength)
    (hWidths : 2100 * A.scale.width ≤ 4 * A.scale.restartLength)
    (hAdjust : 100 * (A.adjustLength : ℤ) ≤ 66 * A.scale.restartLength)
    (hn : A.clock n = 0) (hNorm : ∀ z, n ∣ A.normalize v z - z)
    (hN : A.scale.width ∣ A.scale.restartLength) (hEll : A.scale.stride ∣ A.scale.width)
    (hBaseClose : CloseMod A.scale.stride bound
      ((data A f v s contact).base - A.normalize v s))
    (hD : A.span + A.normalizationBound + bound ≤ D)
    (hNoMarked : A.ζ f s = none → ∀ h, contact = some h → A.η f h = none)
    (hSeparated : ¬ CloseMod A.scale.stride (D + A.adjustLength) offset)
    (hClockGood : ∀ z, MarkerSearch.FirstAfter {i | v i ≠ u i} ((data A f v s contact).base + offset) z →
      A.clock (z - ((data A f v s contact).base + offset) + A.adjustment v u + offset +
        (data A f v s contact).clockCorrection - A.lag) ∉ A.badClock) :
    v = u := by
  have hv : ShortPeriod A.searches.d v := (A.seed_spec.mp H.seed).1
  have hqk := firstAfter_cut hq hCenter H.continuation
  apply continuation_agreement hv hCandidate hSeen hqk (P := offset)
    (c := (data A f v s contact).clockCorrection) (D := D)
  rcases hSkip with hR | hE
  · left
    have he := restart_long_after_cut H HB hq hR hBaseSmall hWindow hWidths
    omega
  · obtain ⟨q', _, hq', _, _, _⟩ := DeepKeep.exceptional_disagreement H.no_marker H.seed H.good_head hE
    have he := MarkerSearch.firstAfter_unique hq (mismatch_found hq').1
    subst q'
    rcases DeepKeep.initial_exception_test HB H hn hNorm hN hEll hBaseClose hD hNoMarked hE hq'
      with hRound | hBad
    · right; right
      have he : q - ((data A f v s contact).base + offset) + offset = q - (data A f v s contact).base := by ring
      exact ⟨he.symm ▸ hRound, hSeparated⟩
    · right; left
      have he : A.adjustedAnchor f v q - ((data A f v s contact).base + offset) + offset =
          A.adjustedAnchor f v q - (data A f v s contact).base := by ring
      exact ⟨by rwa [he], hClockGood⟩

/-- The next join, after one or more matched blocks, needs no compensation
from the original sending head. -/
theorem standard_boundary_agrees (HB : A.Bounds) (H : StandardHead A f v s)
    {offset D : ℤ} (hSkip : SkippedAt A f s)
    (hCandidate : ShortPeriod A.searches.d u)
    (hSeen : AgreesOn f u (s + offset) (s + offset + 2 * (A.adjustLength : ℤ)))
    (hCenter : A.center s ≤ s + offset) (hPure : AgreesOn f v (A.center s) (s + offset))
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q)
    (hWindow : 100 * offset < 30 * A.scale.restartLength)
    (hWidths : 2000 * A.scale.width ≤ 4 * A.scale.restartLength)
    (hAdjust : 100 * (A.adjustLength : ℤ) ≤ 66 * A.scale.restartLength)
    (hN : A.scale.width ∣ A.scale.restartLength) (hEll : A.scale.stride ∣ A.scale.width)
    (hD : A.span + A.normalizationBound ≤ D)
    (hSeparated : ¬ CloseMod A.scale.stride (D + A.adjustLength) offset)
    (hClockGood : ∀ z, MarkerSearch.FirstAfter {i | v i ≠ u i} (s + offset) z →
      A.clock (z - s + A.adjustment v u - A.lag) ∉ A.badClock) :
    v = u := by
  have hv : ShortPeriod A.searches.d v := (A.seed_spec.mp H.seed).1
  have hqk := firstAfter_cut hq hCenter hPure
  have heRead : AgreesOn f u (s + offset) (s + offset + 2 * (A.adjustLength : ℤ)) := by
    simpa [add_assoc] using hSeen
  apply continuation_agreement hv hCandidate heRead hqk (P := offset) (c := 0) (D := D)
  rcases hSkip with hR | hE
  · left
    have hR' : A.scale.restartLength - 20 * A.scale.width ≤ q - s := by
      let noContact : Option ℤ := none
      let legal : (ℤ → α) → ℤ → Prop := fun _ _ => True
      let Δ : Set ℤ := ∅
      have hBase : (data A f v s noContact).base = s := H.normalized
      have S : Sender A f v legal Δ 0 s offset noContact false := by
        refine ⟨H.no_marker, H.good, H.seed, H.no_contact, ?_, ?_, ?_, trivial, by simp⟩
        · simp [noContact]
        · simp [noContact]
        · simpa only [hBase] using hPure
      simpa only [H.normalized] using restart_disagreement_lower S HB hq hR
    omega
  · obtain ⟨q', _, hq', _, _, hf | ⟨hζ, hbad⟩⟩ := DeepKeep.exceptional_disagreement H.no_marker H.seed H.good hE
    all_goals have he := MarkerSearch.firstAfter_unique hq (mismatch_found hq').1; subst q'
    · right; right
      have hF := DeepFilter.close_of_dvd hEll (A.scale.ordinaryFault_close HB.bound_nonneg (HB.width_pos A) hN hf)
      rw [H.normalized] at hF
      have hmod :
          q - s - ((q - s) % A.scale.modulus) * A.scale.stride ≡ q - (s + offset) + offset
            [ZMOD A.scale.stride] := by
        apply Int.modEq_iff_dvd.mpr
        rw [show q - (s + offset) + offset -
            (q - s - ((q - s) % A.scale.modulus) * A.scale.stride) =
          ((q - s) % A.scale.modulus) * A.scale.stride by ring]
        exact dvd_mul_left _ _
      exact ⟨((CloseMod.congr hmod).mp hF).mono hD, hSeparated⟩
    · right; left
      refine ⟨?_, fun z hz => ?_⟩
      · convert hbad using 2
        ring
      · rw [show z - (s + offset) + A.adjustment v u + offset + 0 - A.lag =
          z - s + A.adjustment v u - A.lag by ring]
        exact hClockGood z hz

end StarHeight.DeepJoin
