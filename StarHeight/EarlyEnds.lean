module

public import StarHeight.DeepActual
public import StarHeight.EpisodeContacts
public import StarHeight.Selection

/-! Common endpoints of competing early starts. -/

@[expose] public section
namespace StarHeight.EarlyEnds
open OAI.GeneralizedStarHeight LocalMarkers WordIntervals MarkerSearch
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint DeepActual DeepStop DeepKeep
open scoped Classical

variable {α W : Type*} [AddCommGroup W] {A : Parameters α W} {s t q m : ℤ} {f v : ℤ → α}

def Secondary (A : Parameters α W) (f : ℤ → α) (s : ℤ) : Prop :=
  A.exceptional f s ∧ ¬ A.headFault f s

theorem no_marker (hW : (A.searches.B - 1) * A.searches.S ≤ 2 * A.searches.d)
    (hs : SkippedAt A f s) (hh : ¬ A.headFault f s) : A.η f s = none := by
  cases hη : A.η f s with
  | none => rfl
  | some m =>
    have hz : ∃ a, A.ζ f s = some a := by
      cases hζ : A.ζ f s with
      | some a => exact ⟨a,rfl⟩
      | none => rw [A.small_absent_of_large_absent hW hζ] at hη; contradiction
    obtain ⟨a,ha⟩ := hz
    rcases hs with hs|⟨_,h|h|h⟩
    · simp [A.evaluate_marked hη,marked] at hs
    · contradiction
    · apply (hh (.inr (.inr (.inr ⟨a,ha,?_⟩)))).elim
      simpa [A.evaluate_marked hη,marked,ha] using h
    · simp [A.evaluate_marked hη,marked] at h

theorem secondary_anchor (hW : (A.searches.B - 1) * A.searches.S ≤ 2 * A.searches.d)
    (hs : Secondary A f s) :
    ∃ v q b, A.η f s = none ∧ A.seed f (A.center s) = some v ∧
      A.nextMismatch f v (A.center s) (A.normalize v s) = some q ∧
      A.scale.unmarkedEnd (A.normalize v s) q = some b ∧
      (A.evaluate f s).disagreement = some q ∧ (A.evaluate f s).ending = b := by
  have he := no_marker hW (.inr hs.1) hs.2
  obtain ⟨v,hv⟩ := A.seed_of_no_marker he
  obtain ⟨q,b,hq,hb,hd,hw,_⟩ := unmarked_regular_data he hv hs.1.1
  exact ⟨v,q,b,he,hv,hq,hb,hd,hw⟩

theorem secondary_same (hW : (A.searches.B - 1) * A.searches.S ≤ 2 * A.searches.d)
    (hs : Secondary A f s) (ht : Secondary A f t)
    (hover : (A.searches.d : ℤ)^2 ≤ A.searches.K - |A.center s - A.center t|) :
    (A.evaluate f s).disagreement = (A.evaluate f t).disagreement := by
  obtain ⟨_,_,_,_,hv,hq,_,hd,_⟩ := secondary_anchor hW hs
  obtain ⟨_,_,_,_,hv',hq',_,hd',_⟩ := secondary_anchor hW ht
  rw [hd,hd',(A.mismatch_common_seed hv hv' hover hq hq').2]

private theorem move_first {w : ℤ → α} (hs : A.seed f (A.center s) = some v)
    (ht : A.seed f (A.center t) = some w)
    (hover : (A.searches.d : ℤ)^2 ≤ A.searches.K - |A.center s - A.center t|)
    (hq : FirstAfter {i | f i ≠ v i} (A.center s) q) :
    FirstAfter {i | f i ≠ w i} (A.center t) q := by
  obtain rfl := A.overlap_seeds hs ht hover
  obtain ⟨hlo,hhi⟩ := abs_le.mp (show |A.center s - A.center t| ≤ A.searches.K by
    have := sq_nonneg (A.searches.d:ℤ);omega)
  refine ⟨hq.1,?_,?_⟩
  · by_contra! he
    exact hq.1 ((A.seed_spec.mp hs).2 q hq.2.1 (by omega))
  · intro i hi hi'
    by_cases h : A.center s ≤ i
    · exact hq.2.2 i hi h
    exact (hi ((A.seed_spec.mp ht).2 i hi' (by omega))).elim

private theorem restart_lower (H : A.Bounds) (hη : A.η f s = none)
    (hv : A.seed f (A.center s) = some v) (hr : (A.evaluate f s).regular = false)
    (hq : FirstAfter {i | f i ≠ v i} (A.center s) q) :
    A.scale.upper ((q-A.normalize v s)%A.scale.modulus) ≤ q - A.normalize v s := by
  by_contra! h
  have hπ := H.width_pos
  have hu := DeepTracking.upper_lt H (q-A.normalize v s)
  have hs : q < A.normalize v s + A.scale.stop := by unfold Scale.stop;omega
  have hn : A.nextMismatch f v (A.center s) (A.normalize v s) = some q := by
    rw [nextMismatch,DeepCross.first_mismatch_from_disagreement hq,ite_eq_left hs]
  simp only [Parameters.evaluate,hη,hv,unmarked,hn,Scale.unmarkedEnd,ite_eq_left h] at hr
  split_ifs at hr

theorem common_second (H : A.Bounds) (hW : (A.searches.B - 1) * A.searches.S ≤ 2 * A.searches.d)
    (hs : (A.evaluate f s).regular = false) (hh : ¬ A.headFault f s)
    (hc : A.contactBase f s = none) (ht : Secondary A f t)
    (hover : (A.searches.d : ℤ)^2 ≤ A.searches.K - |A.center t - A.center s|)
    (hnear : |t-s| + A.normalizationBound ≤ A.scale.width) :
    ∃ v q, A.seed f (A.center s) = some v ∧ (A.evaluate f t).disagreement = some q ∧
      A.scale.upper ((q-A.normalize v s)%A.scale.modulus) ≤ q-A.normalize v s ∧
      q-A.normalize v s < A.scale.stop ∧
      (A.evaluate f t).ending = q + 15*A.scale.width ∧ (A.evaluate f s).ending = (A.evaluate f t).ending := by
  have hη := no_marker hW (.inl hs) hh
  obtain ⟨w,hw⟩ := A.seed_of_no_marker hη
  obtain ⟨v,q,b,_,hv,hq,hb,hd,he⟩ := secondary_anchor hW ht
  obtain rfl := A.overlap_seeds hv hw hover
  have hq' := move_first hv hw hover (mismatch_found hq).1
  have hl := restart_lower H hη hw hs hq'
  have hst := (upper_ge_minimum H _).trans hl
  have ht' := regular_distance_upper H hb
  have hnorm := H.normalization v s
  have hnorm' := H.normalization v t
  have hπ := H.width_pos
  have hnear' := abs_le.mp (show |t-s| ≤ A.scale.width-A.normalizationBound by omega)
  have hstop : q-A.normalize v s < A.scale.stop := by unfold Scale.stop;omega
  have low : ¬ q-A.normalize v t < A.scale.lower ((q-A.normalize v t)%A.scale.modulus) := by
    have := lower_lt_two_before_upper H (q-A.normalize v t)
    omega
  have hbt : (A.evaluate f t).ending = q + 15*A.scale.width := by
    rw [he]
    unfold Scale.unmarkedEnd at hb
    rw [ite_eq_right low] at hb
    split at hb
    · exact (Option.some.inj hb).symm
    · contradiction
  refine ⟨v,q,hw,hd,hl,hstop,hbt,?_⟩
  rw [hbt,evaluate_false_eq_restart hη hw hs]
  simp [restart,hh,hc,nextMismatch,DeepCross.first_mismatch_from_disagreement hq',
    show q < A.normalize v s + A.scale.stop by omega,Scale.restartEnd,hstop]


theorem mismatch_equal {a b limit : ℤ}
    (h : AgreesOn f v (min a b) (max a b)) :
    mismatch f v a limit = mismatch f v b limit := by
  apply MarkerSearch.search_ext
  intro i hi
  have hne : ¬ (min a b ≤ i ∧ i < max a b) := fun he => hi (h _ he.1 he.2)
  omega

private theorem agree_before (H : A.Bounds) (hη : A.η f s = none)
    (hv : A.seed f (A.center s) = some v) (hr : (A.evaluate f s).regular = false) :
    AgreesOn f v (A.center s) (A.normalize v s + A.scale.restartLength - 20*A.scale.width) := by
  intro z hz hz'
  by_contra h
  rcases search_some_or_none {i | f i ≠ v i} (A.center s) z with hn|⟨q,hq,hq'⟩
  · exact hn z h hz le_rfl
  · have := (upper_ge_minimum H _).trans (restart_lower H hη hv hr hq)
    omega

theorem shared_unmarked (H : A.Bounds)
    (hs : (A.evaluate f s).regular = false) (hh : ¬ A.headFault f s)
    (hsη : A.η f s = none) (htη : A.η f t = none) (ht : A.headFault f t)
    (hc : A.contactBase f s = some (A.headBase f t))
    (hover : (A.searches.d : ℤ)^2 ≤ A.searches.K - |A.center s - A.center t|)
    (hnear : |t-s| + A.normalizationBound ≤ A.scale.width) :
    (A.evaluate f s).ending = (A.evaluate f t).ending := by
  obtain ⟨v,hv⟩ := A.seed_of_no_marker hsη
  obtain ⟨w,hw⟩ := A.seed_of_no_marker htη
  obtain rfl := A.overlap_seeds hv hw hover
  have hb : A.headBase f t = A.normalize v t := by simp [headBase,htη,hw]
  have he := evaluate_false_eq_restart hsη hv hs
  rw [hb] at hc
  have hsame : A.nextMismatch f v (A.center s) (A.normalize v t) =
      A.nextMismatch f v (A.center t) (A.normalize v t) := by
    apply mismatch_equal
    intro i hi hi'
    have := sq_nonneg (A.searches.d : ℤ)
    have hh := abs_le.mp (show |A.center s - A.center t| ≤ A.searches.K by omega)
    by_cases h : A.center s ≤ i
    · exact (A.seed_spec.mp hv).2 _ h (by omega)
    · exact (A.seed_spec.mp hw).2 _ (by omega) (by omega)
  rw [he]
  simp only [restart,ite_eq_right hh,hc,Option.getD_some,hsame]
  cases hr : (A.evaluate f t).regular with
  | false =>
    rw [evaluate_false_eq_restart htη hw hr]
    simp [restart,ht]
  | true =>
    obtain ⟨q,b,hq,hb,_,hend,_⟩ := unmarked_regular_data htη hw hr
    have hq' := (mismatch_found (hsame.trans hq)).1
    have hd := (upper_ge_minimum H _).trans (restart_lower H hsη hv hs hq')
    have hs' := H.normalization v s
    have ht' := H.normalization v t
    have hπ := H.width_pos
    have ha := abs_le.mp (show |t-s| ≤ A.scale.width - A.normalizationBound by omega)
    have hu := regular_distance_upper H hb
    have hlo := lower_lt_two_before_upper H (q-A.normalize v t)
    have hstop : q-A.normalize v t < A.scale.stop := by unfold Scale.stop;omega
    unfold Scale.unmarkedEnd at hb
    rw [ite_eq_right (by omega)] at hb
    split at hb
    · rw [hend,hq,Scale.restartEnd,ite_eq_left hstop]
      exact Option.some.inj hb
    · contradiction

theorem shared_marked (H : A.Bounds)
    (hs : (A.evaluate f s).regular = false) (hh : ¬ A.headFault f s)
    (hsη : A.η f s = none) (htη : A.η f t = some m)
    (hv : A.seed f (A.center s) = some v)
    (hc : A.contactBase f s = some (A.headBase f t))
    (hnear : |t-s| + A.normalizationBound ≤ A.scale.width)
    (haux : A.center s ≤ m + A.auxiliary)
    (hspace : m+A.auxiliary+A.adjustLength ≤
      A.normalize v s + A.scale.restartLength - 20*A.scale.width) :
    (A.evaluate f s).ending = (A.evaluate f t).ending := by
  have hpre := agree_before H hsη hv hs
  have hadj : A.adjustmentSeed f (m + A.auxiliary) = some v :=
    (A.adjustmentSeed_spec).mpr ⟨(A.seed_spec.mp hv).1,
      fun i hi hi' => hpre i (by omega) (by omega)⟩
  have hb : A.headBase f t = A.normalize v (A.scale.markedBase t m) := by
    simp [headBase,htη,hadj]
  let base := A.normalize v (A.scale.markedBase t m)
  have hb' : base < t - 2*A.scale.width := by
    have h := (DeepHead.marked_base_bounds A H (f := f) (h := t) (m := m)).2
    rwa [DeepHead.marked_base_eq_of_auxiliary A hadj] at h
  have hsame : A.nextMismatch f v (A.center s) base = A.nextMismatch f v (m+A.auxiliary) base := by
    apply mismatch_equal
    intro i hi hi'
    exact hpre i (by omega) (by omega)
  rw [hb] at hc
  rw [evaluate_false_eq_restart hsη hv hs,A.evaluate_marked htη]
  simp only [restart,ite_eq_right hh,hc,Option.getD_some,marked,hadj,Option.map_some,Option.bind_some]
  change A.scale.restartEnd base (A.nextMismatch f v (A.center s) base) =
    A.scale.markedEnd base (A.nextMismatch f v (m+A.auxiliary) base)
  rw [← hsame]
  cases hq : A.nextMismatch f v (A.center s) base with
  | none => rfl
  | some q =>
    have hq' := (mismatch_found hq).1
    have hd := (upper_ge_minimum H _).trans (restart_lower H hsη hv hs hq')
    have hs' := H.normalization v s
    have hπ := H.width_pos
    have ha := abs_le.mp (show |t-s| ≤ A.scale.width - A.normalizationBound by omega)
    simp [Scale.restartEnd,Scale.markedEnd,
      show A.scale.restartLength - 21*A.scale.width ≤ q-base by omega]

end StarHeight.EarlyEnds
