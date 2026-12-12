module

public import StarHeight.DeepPure
public import StarHeight.DeepBoundary

@[expose] public section

namespace StarHeight.DeepEarlyCross

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint
open DeepCross DeepStop DeepTracking

variable {α V : Type*} [AddCommGroup V]
variable {A : Parameters α V}

private theorem standard_round_clear (S : Scale) {w U r : ℤ}
    (hB : 0 < S.modulus) (hStride : 0 < S.stride) (hWidth : S.width = S.modulus * S.stride)
    (hw : 0 ≤ w) (hU : 0 ≤ U) (hL : w < r) (hR : r < S.stride - w - U) :
    w < S.roundState r ∧ S.roundState r < S.width - w - U := by
  let u := r % S.modulus
  have hu₀ : 0 ≤ u := Int.emod_nonneg _ hB.ne'
  have hu₁ : u < S.modulus := Int.emod_lt_of_pos _ hB
  change w < ((r - u * S.stride) % S.width) ∧
    ((r - u * S.stride) % S.width) < S.width - w - U
  have hWidthPos : S.stride ≤ S.width := by
    rw [hWidth]
    exact le_mul_of_one_le_left hStride.le (by omega)
  by_cases he : u = 0
  · rw [he, zero_mul, sub_zero, Int.emod_eq_of_lt (by omega) (by omega)]
    exact ⟨hL, by omega⟩
  · have huL : S.stride ≤ u * S.stride := le_mul_of_one_le_left hStride.le (by omega)
    have huU : u * S.stride < S.width := hWidth ▸ mul_lt_mul_of_pos_right hu₁ hStride
    have huU' : u * S.stride + S.stride ≤ S.width := by
      rw [← add_one_mul, hWidth]
      exact mul_le_mul_of_nonneg_right (by omega) hStride.le
    have hEq : ((r - u * S.stride) % S.width) = S.width + r - u * S.stride := by
      rw [← Int.add_emod_right (r - u * S.stride) S.width]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      ring
    rw [hEq]
    constructor <;> omega

theorem short_standard_disagreement_good (B : A.Bounds) {w U r : ℤ}
    (hw : 0 ≤ w) (hU : 0 ≤ U) (hL : w < r) (hR : r < A.scale.stride - w - U)
    (hEarly : r + w + U < A.scale.restartLength - 25 * A.scale.width) :
    r < A.scale.lower (r % A.scale.modulus) ∧ ¬ A.scale.ordinaryFault w U true r := by
  have hB : 0 < A.scale.modulus := A.same_modulus ▸ A.searches.B_pos
  have hWidth := B.width_pos A
  have hProd := mul_nonneg (Int.emod_nonneg r hB.ne') B.stride_pos.le
  have hClr := standard_round_clear A.scale hB B.stride_pos B.width hw hU hL hR
  have hLow : r < A.scale.lower (r % A.scale.modulus) := by
    unfold Scale.lower
    omega
  refine ⟨hLow, ?_⟩
  unfold Scale.ordinaryFault
  dsimp only
  rw [ite_eq_left rfl]
  intro h
  rcases h with h | ⟨h, _⟩ | ⟨_, h | h⟩
  · have h₀ := (abs_le.mp h).1
    unfold Scale.lower at h₀
    omega
  · unfold Scale.upper at h
    omega
  · omega
  · omega

/-- A short disagreement with a good clock at a truly standard start
would be a regular episode, excluding it from the skipped parsing. -/
theorem standard_disagreement_excluded (B : A.Bounds) {f v : ℤ → α} {s q : ℤ}
    (H : StandardHead A f v s) (hSkip : SkippedAt A f s)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q)
    (hw : 0 ≤ A.span) (hL : A.span < q - s)
    (hR : q - s < A.scale.stride - A.span - A.normalizationBound)
    (hEarly : q - s + A.span + A.normalizationBound < A.scale.restartLength - 25 * A.scale.width)
    (hClock : A.clock (A.adjustedAnchor f v q - (s + A.lag)) ∉ A.badClock) : False := by
  have h₂ := short_standard_disagreement_good B hw B.bound_nonneg hL hR hEarly
  have he : A.evaluate f s = A.unmarked f s v := by simp only [evaluate, H.no_marker, H.seed]
  have hS : q < s + A.scale.stop := by
    have hWidthPos := B.width_pos A
    have hU := B.bound_nonneg
    unfold Scale.stop
    omega
  have hQ : A.nextMismatch f v (A.center s) s = some q := by
    unfold nextMismatch
    rw [first_mismatch_from_disagreement hq, ite_eq_left hS]
  have hEnd : A.scale.unmarkedEnd s q = some
      (s + A.scale.restartLength - 2 * A.scale.width + A.scale.roundState (q - s)) := by
    simp only [Scale.unmarkedEnd, ite_eq_left h₂.1]
  have hr : (A.evaluate f s).regular = true := by
    simp only [he, unmarked, H.normalized, hQ, hEnd]
  have hEx : ¬ A.exceptional f s := by
    unfold exceptional
    simp only [he, unmarked, H.normalized, hQ, hEnd, H.no_anchor, Option.getD_none]
    simpa only [H.good, hClock, false_or, true_and, decide_true] using h₂.2
  rcases hSkip with h | h
  · rw [hr] at h
    cases h
  · exact hEx h

/-- At a standard start reached after a large padding block, changing to
a different legal rotation produces the prohibited short disagreement. -/
theorem rotation_after_early_block (B : A.Bounds) {f v u : ℤ → α} {s k : ℤ}
    (H : StandardHead A f v s) (hSkip : SkippedAt A f s)
    (hu : ShortPeriod A.searches.d u)
    (hSk : A.center s ≤ k) (hPure : AgreesOn f v (A.center s) k)
    (hNext : AgreesOn f u k (k + 2 * (A.adjustLength : ℤ)))
    (hw : 0 ≤ A.span) (hL : A.span < k - s)
    (hR : k - s + A.adjustLength ≤ A.scale.stride - A.span - A.normalizationBound)
    (hEarly : k - s + A.adjustLength + A.span + A.normalizationBound ≤
      A.scale.restartLength - 25 * A.scale.width)
    (hClock : ∀ q, MarkerSearch.FirstAfter {i | v i ≠ u i} k q →
      A.clock (q - s + A.adjustment v u - A.lag) ∉ A.badClock) : u = v := by
  by_contra hNe
  obtain ⟨q, hq, hqR⟩ := first_rotation_mismatch (k := k) (A.seed_spec.mp H.seed).1 hu (Ne.symm hNe)
  have hq₁ : k ≤ q := hq.2.1
  have hF : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q := by
    have hEq := hNext q hq₁ (by omega)
    refine ⟨fun he => hq.1 (he.symm.trans hEq), hSk.trans hq₁, ?_⟩
    intro i hi hi'
    by_cases h : i < k
    · exact (hi (hPure i hi' h)).elim
    · by_contra! hb
      have hEq' := hNext i (le_of_not_gt h) (by omega)
      exact hi (hEq'.trans (agrees_before_first hq i (le_of_not_gt h) hb).symm)
  have hAux : A.adjustmentSeed f q = some u := A.adjustmentSeed_spec.mpr
    ⟨hu, fun i hi hi' => hNext i (hq₁.trans hi) (by omega)⟩
  apply standard_disagreement_excluded B H hSkip hF hw (by omega) (by omega) (by omega)
  rw [adjustedAnchor, hAux, show q + A.adjustment v u - (s + A.lag) =
    q - s + A.adjustment v u - A.lag by ring]
  exact hClock q hq

end StarHeight.DeepEarlyCross
