module

public import StarHeight.DeepKeep
public import StarHeight.DeepCoverage

@[expose] public section

namespace StarHeight.DeepActual

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint
open DeepStop DeepTracking DeepKeep

variable {α V : Type*} [AddCommGroup V]
variable {A : Parameters α V} {f v : ℤ → α} {s q : ℤ}

theorem evaluate_false_eq_restart
    (hη : A.η f s = none) (hSeed : A.seed f (A.center s) = some v)
    (hRestart : (A.evaluate f s).regular = false) :
    A.evaluate f s = A.restart f s v (A.normalize v s) := by
  have hEval : A.evaluate f s = A.unmarked f s v := by simp [Parameters.evaluate, hη, hSeed]
  rw [hEval] at hRestart ⊢
  cases hq : A.nextMismatch f v (A.center s) (A.normalize v s) with
  | none => simp [Parameters.unmarked, hq]
  | some q =>
    cases hb : A.scale.unmarkedEnd (A.normalize v s) q with
    | none => simp [Parameters.unmarked, hq, hb]
    | some b => simp [Parameters.unmarked, hq, hb] at hRestart

theorem sender_restart_tail_of_class {Δ : Set ℤ} {I P : ℤ} {legal : (ℤ → α) → ℤ → Prop}
    {contact : Option ℤ} {middle : Bool}
    (S : DeepHead.Sender A f v legal Δ I s P contact middle)
    (hRestart : (A.evaluate f s).regular = false)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q) :
    (A.evaluate f s).ending = tailEnd A.scale (DeepHead.data A f v s contact).base q := by
  rw [evaluate_false_eq_restart S.no_marker S.seed hRestart]
  change A.scale.restartEnd (A.restart f s v (A.normalize v s)).base
    (A.nextMismatch f v (A.center s) (A.restart f s v (A.normalize v s)).base) = _
  rw [same_restart_base S]
  exact tailEnd_eq_restartEnd_first hq

theorem lower_lt_two_before_upper (H : A.Bounds) (r : ℤ) :
    A.scale.lower (r % A.scale.modulus) < A.scale.restartLength - 24 * A.scale.width := by
  unfold Scale.lower
  have hp := A.searches.B_pos
  have hm : 0 < A.scale.modulus := A.same_modulus ▸ hp
  have hres := Int.emod_lt_of_pos r hm
  have hs := mul_lt_mul_of_pos_right hres H.stride_pos
  rw [← H.width] at hs
  omega

theorem upper_ge_minimum (H : A.Bounds) (r : ℤ) :
    A.scale.restartLength - 20 * A.scale.width ≤ A.scale.upper (r % A.scale.modulus) := by
  have hm : 0 < A.scale.modulus := A.same_modulus ▸ A.searches.B_pos
  have h := mul_nonneg (Int.emod_nonneg r hm.ne') H.stride_pos.le
  unfold Scale.upper
  omega

theorem marked_initial_tail {Δ : Set ℤ} {I P : ℤ} {legal : (ℤ → α) → ℤ → Prop}
    {contact : Option ℤ} {middle : Bool}
    (S : DeepHead.Sender A f v legal Δ I s P contact middle) (H : A.Bounds)
    (hTest : A.scale.restartLength - 19 * A.scale.width ≤
      q - (DeepHead.data A f v s contact).base)
    (hWidth : A.normalize v s - 4 * A.scale.width ≤ (DeepHead.data A f v s contact).base)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q) :
    (A.evaluate f s).ending = tailEnd A.scale (DeepHead.data A f v s contact).base q := by
  cases hClass : (A.evaluate f s).regular with
  | false => exact sender_restart_tail_of_class S hClass hq
  | true =>
    obtain ⟨q', e, hq', hEnd, _, hend, _⟩ := unmarked_regular_data S.no_marker S.seed hClass
    have hFirst := (mismatch_found hq').1
    have he := MarkerSearch.firstAfter_unique hq hFirst
    subst q'
    have hLow := lower_lt_two_before_upper H (q - A.normalize v s)
    have hUp := regular_distance_upper H hEnd
    have hWidthPos := H.width_pos
    have hc : ¬ q - A.normalize v s < A.scale.lower ((q - A.normalize v s) % A.scale.modulus) := by omega
    have hstop : q - (DeepHead.data A f v s contact).base < A.scale.stop := by
      unfold Scale.stop
      omega
    rw [hend, tailEnd, ite_eq_left hstop]
    dsimp only [Scale.unmarkedEnd] at hEnd
    simp only [ite_eq_right hc] at hEnd
    split at hEnd
    · exact (Option.some.inj hEnd).symm
    · simp at hEnd

theorem tail_at_standard {P : Fields}
    (H : A.Bounds) (T : StandardHead A f v s)
    (hShift : P.normalizedShift ≤ A.scale.width)
    (hPass : TailTest A.scale P (q - s))
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q) :
    (A.evaluate f s).ending = tailEnd A.scale s q := by
  apply T.tail hq
  have hπ := H.width_pos
  have h₁ := lower_lt_two_before_upper H (q - s)
  have h₂ := upper_ge_minimum H (q - s + P.normalizedShift)
  cases h : P.row <;> simp only [TailTest, h] at hPass <;> omega

theorem middle_at_standard (T : StandardHead A f v s) (H : A.Bounds)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q)
    (hTest : q - s < A.scale.upper ((q - s) % A.scale.modulus))
    {b : ℤ} (hEnd : A.scale.unmarkedEnd s q = some b) :
    (A.evaluate f s).ending = b := by
  have hπ := H.width_pos
  have h₁ := upper_lt H (q - s)
  have hq' : q < s + A.scale.stop := by unfold Scale.stop; omega
  have hNext : A.nextMismatch f v (A.center s) s = some q := by
    unfold Parameters.nextMismatch
    rw [DeepCross.first_mismatch_from_disagreement hq]
    exact ite_eq_left hq'
  simp [Parameters.evaluate, T.no_marker, T.seed, Parameters.unmarked, T.normalized, hNext, hEnd]

theorem result_endpoint_boundary {origin t endPos : ℤ} (H : A.Bounds)
    (hLength : 11 * A.scale.width < A.scale.restartLength)
    (hStart : Boundaries A f origin t) (hSkip : SkippedAt A f t)
    (hEnd : (A.evaluate f t).ending = endPos) : Boundaries A f origin endPos := by
  have hpos := (A.length_bounds H f t).1
  exact hStart.advance hSkip hEnd (by omega)

/-- A short overrun occurs before the band in which a delayed translation is possible. -/
theorem short_overrun_before_late (H : A.Bounds) {G r : ℤ}
    (hMargin : G < A.scale.restartLength - 20 * A.scale.width) (hShort : r ≤ G) :
    r < A.scale.upper (r % A.scale.modulus) :=
  (hShort.trans_lt hMargin).trans_le (upper_ge_minimum H r)

end StarHeight.DeepActual
