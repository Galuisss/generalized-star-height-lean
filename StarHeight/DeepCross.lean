module

public import StarHeight.DeepFilter

@[expose] public section

namespace StarHeight.DeepCross

open EpisodeTerminal.Parameters
open OAI.GeneralizedStarHeight LocalMarkers EpisodeTerminal EpisodeDeep

variable {α V : Type*} [AddCommGroup V]
variable {A : Parameters α V} {f v u : ℤ → α} {k q : ℤ}

def ShortPeriod (d : ℕ) (v : ℤ → α) : Prop :=
  ∃ p : ℕ, 0 < p ∧ p < d ∧ Function.Periodic v (p : ℤ)

theorem short_agreement {d r : ℕ}
    (hv : ShortPeriod d v) (hu : ShortPeriod d u) (hr : d ^ 2 ≤ r)
    (h : AgreesOn v u k (k + r)) : v = u :=
  short_continuations_equal (w := v) (K := r) (z := k) (z' := k)
    ⟨hv, fun _ _ _ => rfl⟩ ⟨hu, h⟩ (by simp; exact_mod_cast hr)

theorem agrees_before_first {l q : ℤ}
    (h : MarkerSearch.FirstAfter {i | f i ≠ v i} l q) : AgreesOn f v l q := by
  intro i hi hi'
  by_contra hne
  exact (not_le_of_gt hi') (h.2.2 i hne hi)

theorem first_mismatch_before {l e : ℤ} (h : mismatch f v l e = none) :
    AgreesOn f v l e := by
  intro i hi hi'
  by_contra hne
  exact MarkerSearch.search_none.mp h i hne hi (by omega)

theorem first_mismatch_from_disagreement {l e q : ℤ}
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} l q) :
    mismatch f v l e = if q < e then some q else none := by
  by_cases h : q < e
  · rw [ite_eq_left h]
    exact MarkerSearch.search_some.mpr ⟨hq, by omega⟩
  · rw [ite_eq_right h]
    apply MarkerSearch.search_none.mpr
    intro i hi hil hie
    exact h (lt_of_le_of_lt (hq.2.2 i hi hil) (by omega))

/-- If two short-period rotations are distinct, their common prefix
ends before the short adjustment window. -/
theorem first_rotation_mismatch (hv : ShortPeriod A.searches.d v) (hu : ShortPeriod A.searches.d u)
    (hne : v ≠ u) :
    ∃ z, MarkerSearch.FirstAfter {i | v i ≠ u i} k z ∧ z < k + A.adjustLength := by
  cases h : mismatch v u k (k + A.adjustLength) with
  | none => exact (hne (short_agreement hv hu A.adjustMin (first_mismatch_before h))).elim
  | some z => exact ⟨z, mismatch_found h⟩

/-- An alternative long legal rotation would expose its template in the
window immediately after its first disagreement with the old rotation. -/
theorem mismatch_reveals_new_rotation (hv : ShortPeriod A.searches.d v)
    (hu : ShortPeriod A.searches.d u) (hne : v ≠ u)
    (hReal : AgreesOn f u k (k + 2 * (A.adjustLength : ℤ)))
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} k q) :
    MarkerSearch.FirstAfter {i | v i ≠ u i} k q ∧
      q < k + A.adjustLength ∧ A.adjustmentSeed f q = some u := by
  obtain ⟨z, hz, hz'⟩ := first_rotation_mismatch (A := A) (k := k) hv hu hne
  have hZ : MarkerSearch.FirstAfter {i | f i ≠ v i} k z := by
    refine ⟨?_, hz.2.1, ?_⟩
    · change f z ≠ v z
      rw [hReal z hz.2.1 (by omega)]
      exact Ne.symm hz.1
    · intro i hi hi'
      by_contra! hlt
      apply (not_le_of_gt hlt)
      apply hz.2.2 i ?_ hi'
      change f i ≠ v i at hi
      rw [hReal i hi' (by omega)] at hi
      exact hi.symm
  have he := MarkerSearch.firstAfter_unique hq hZ
  subst z
  exact ⟨hz, hz', A.adjustmentSeed_spec.mpr ⟨hu, fun i hi hi' =>
    hReal i (hq.2.1.trans hi) (by omega)⟩⟩

/-- The two possible failure tests on a non-restart are exactly what excludes
a change of legal rotation at the next join. -/
theorem continuation_agreement (hv : ShortPeriod A.searches.d v)
    (hu : ShortPeriod A.searches.d u)
    (hReal : AgreesOn f u k (k + 2 * (A.adjustLength : ℤ)))
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} k q)
    {P c D : ℤ}
    (hReason : k + A.adjustLength ≤ q ∨
      (A.clock (A.adjustedAnchor f v q - k + P + c - A.lag) ∈ A.badClock ∧
        (∀ z, MarkerSearch.FirstAfter {i | v i ≠ u i} k z →
          A.clock (z - k + A.adjustment v u + P + c - A.lag) ∉ A.badClock)) ∨
      (CloseMod A.scale.stride D (q - k + P) ∧
        ¬ CloseMod A.scale.stride (D + A.adjustLength) P)) :
    v = u := by
  by_contra! hne
  obtain ⟨hfirst, hshort, hseed⟩ :=
    mismatch_reveals_new_rotation hv hu hne hReal hq
  rcases hReason with hlong | ⟨hbad, hgood⟩ | ⟨hround, hsep⟩
  · omega
  · apply hgood q hfirst
    rw [Parameters.adjustedAnchor, hseed] at hbad
    convert hbad using 2; ring
  · have hdist : |q - k| ≤ (A.adjustLength : ℤ) := by
      have hq₀ := hq.2.1
      rw [abs_of_nonneg (by omega)]
      omega
    exact DeepFilter.short_disagreement_excluded hdist hsep hround

theorem continuation_agreement_of_full_head (hv : ShortPeriod A.searches.d v)
    (hu : ShortPeriod A.searches.d u)
    (hf : AgreesOn f v k (k + A.adjustLength))
    (hg : AgreesOn f u k (k + A.adjustLength)) : v = u :=
  short_agreement hv hu A.adjustMin (fun i hi hi' => (hf i hi hi').symm.trans (hg i hi hi'))

/-- A bad adjusted clock excludes a disagreement in the short early test window. -/
theorem clock_disagreement_far {P c M0 K : ℤ}
    (hbad : A.clock (A.adjustedAnchor f v q - k + P + c - A.lag) ∈ A.badClock)
    (hAdjust : 0 ≤ A.adjustedAnchor f v q - q ∧ A.adjustedAnchor f v q - q ≤ K)
    (hq : k ≤ q)
    (hGood : ∀ b, 0 ≤ b → b ≤ M0 + K → A.clock (P + c + b - A.lag) ∉ A.badClock) :
    M0 < q - k := by
  by_contra! h
  apply hGood (A.adjustedAnchor f v q - k) (by omega) (by omega)
  convert hbad using 2; ring

end StarHeight.DeepCross
