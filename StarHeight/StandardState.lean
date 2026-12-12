module

public import StarHeight.GridState

/-! The last standard restart cannot generate another local correction.
A secondary origin at a neighboring offset would be middle, using the
same continuation from its last early boundary. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program
open OAI.GeneralizedStarHeight LocalMarkers WordIntervals
open EpisodeTerminal EpisodeTerminal.Parameters EarlyState EarlyEnds DeepStop DeepHead DeepTracking DeepCross
open scoped Classical

variable {α W M : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N : ℕ}
  (P : Program α W M g K r d N) {f v : ℤ → α} {s t q k : ℤ}

theorem offset_range_of_pair (hp : P.pair f s k t) :
    t-s ∈ P.Δ ∧ -(t-s) ∈ P.Δ := by
  have h₁ := hp.1
  have h₂ := P.S.accepts_offset P.A f hp.2.1
  exact ⟨⟨_,h₁,_,h₂,by ring⟩,⟨_,h₂,_,h₁,by ring⟩⟩

theorem neighbor_middle (hseed : P.E.seed f (P.E.center s) = some v)
    (hNorm : P.E.normalize v s = s)
    (hp : P.pair f s k t) (hsec : Secondary P.E f t)
    (hQ : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q)
    (hLong : 100*P.E.scale.width ≤ P.E.scale.restartLength)
    (hLate : P.E.scale.restartLength-22*P.E.scale.width ≤ q-s)
    (ha : AgreesOn f v (t+P.I) q) : False := by
  obtain ⟨v',q',_,hη,hv',hq',_,hd,_⟩ := secondary_anchor (A := P.E) P.geometry.sweep hsec
  have hq : mismatch f v (P.E.center s) (q+1) = some q :=
    MarkerSearch.search_some.mpr ⟨hQ,by omega⟩
  obtain ⟨rfl,rfl⟩ := P.E.mismatch_common_seed hseed hv' (P.overlap (P.near hp)) hq hq'
  have hδ := (P.offset_range_of_pair hp).1
  have hnear := (abs_le.mp (P.near hp)).2
  have h₁ : P.S.H + P.E.normalizationBound ≤ P.E.scale.width := P.geometry.near
  have hB : P.E.Bounds := P.geometry.bounds
  have hπ := hB.width_pos
  have h₂ := hB.bound_nonneg
  have h₃ := (hB.normalization v t).2
  apply hp.2.2
  refine ⟨hsec.1,hη,v,q,hv',hd,by omega,⟨t-s,hδ,?_⟩,ha⟩
  rw [show t-(t-s)=s by ring,hNorm]

theorem late_neighbor (H : StandardHead P.E f v s)
    (hp : P.pair f s k t) (hsec : Secondary P.E f t)
    (hQ : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q)
    (hLong : 100*P.E.scale.width ≤ P.E.scale.restartLength)
    (hLate : P.E.scale.restartLength-22*P.E.scale.width ≤ q-s)
    (hGap : ∀ δ ∈ P.Δ, δ ≤ P.I)
    (ha : AgreesOn f v s q) : False := by
  have hδ := hGap _ (P.offset_range_of_pair hp).2
  exact P.neighbor_middle H.seed H.normalized hp hsec hQ hLong hLate (fun i hi hi' => ha i (by omega) hi')

theorem late_standard_zero (H : StandardHead P.E f v s)
    (hQ : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q)
    (hLong : 100*P.E.scale.width ≤ P.E.scale.restartLength)
    (hLate : P.E.scale.restartLength-22*P.E.scale.width ≤ q-s)
    (hGap : ∀ δ ∈ P.Δ, δ ≤ P.I)
    (hZero : 0 ∈ P.Δ) (ha : AgreesOn f v s q) (hskip : SkippedAt P.E f s)
    (r₀ : Memory M g K r) : P.localTerm f s r₀ = 0 := by
  have hc := P.no_contact_at_standard H
  rcases hskip with hr|hex
  · have hs := P.restart_ineligible hr H.good
    apply P.S.zero_correction P.A f (P.middle f) (P.F f) P.β hs hc
    intro k t hp
    have hsec : P.S.candidate P.A f t :=
      (P.S.no_contact_pair P.A f hp.2.1 hp.1 hs hc).selected.passes.eligible
    exact P.late_neighbor H hp hsec.1 hQ hLong hLate hGap ha
  · have he : P.S.eligible P.A f s := .inr ⟨⟨hex,H.good⟩,by
      rintro ⟨_,_,_,_,h,_⟩
      rw [hc] at h
      contradiction⟩
    obtain ⟨q',_,h',_,hd,_⟩ := DeepKeep.unmarked_regular_data H.no_marker H.seed hex.1
    obtain rfl := MarkerSearch.firstAfter_unique hQ (mismatch_found h').1
    have hm : P.middle f s := by
      refine ⟨hex,H.no_marker,v,q,H.seed,hd,?_,⟨0,hZero,by simpa using H.normalized⟩,?_⟩
      · have hB : P.E.Bounds := P.geometry.bounds
        have hπ := hB.width_pos
        rw [H.normalized];omega
      · have := hGap 0 hZero
        exact fun i hi hi' => ha i (by omega) hi'
    rw [localTerm,Scheme.correction,ite_eq_left he,ite_eq_left hm]

theorem standard_reject_pair (H : StandardHead P.E f v s)
    (hQ : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q)
    (hLong : 100*P.E.scale.width ≤ P.E.scale.restartLength)
    (hLate : P.E.scale.upper ((q-s)%P.E.scale.modulus) ≤ q-s)
    (hGap : ∀ δ ∈ P.Δ, δ ≤ P.I)
    (ha : AgreesOn f v s q) (hr : (P.E.evaluate f s).regular = false) :
    ∀ d, P.S.correction P.A f (P.middle f) (P.F f) P.β s d = 0 := by
  have hc := P.no_contact_at_standard H
  have hs := P.restart_ineligible hr H.good
  have hB : P.E.Bounds := P.geometry.bounds
  have hπ := hB.width_pos
  have hq := (DeepActual.upper_ge_minimum hB _).trans hLate
  refine P.S.zero_correction _ _ _ _ _ hs hc ?_
  intro k t hp
  have hsec : P.S.candidate P.A f t :=
    (P.S.no_contact_pair P.A f hp.2.1 hp.1 hs hc).selected.passes.eligible
  exact P.late_neighbor H hp hsec.1 hQ hLong (by omega) hGap ha

theorem late_restart (hη : P.E.η f s = none) (hseed : P.E.seed f (P.E.center s) = some v)
    (hQ : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q)
    (hLate : P.E.scale.upper ((q-P.E.normalize v s)%P.E.scale.modulus) ≤ q-P.E.normalize v s) :
    (P.E.evaluate f s).regular = false := by
  have hB : P.E.Bounds := P.geometry.bounds
  have h₁ := DeepActual.lower_lt_two_before_upper hB (q-P.E.normalize v s)
  have h₂ := (DeepActual.upper_ge_minimum hB _).trans hLate
  have hπ := hB.width_pos
  have hlo : ¬ q-P.E.normalize v s < P.E.scale.lower ((q-P.E.normalize v s)%P.E.scale.modulus) := by omega
  simp only [evaluate,hη,hseed,unmarked,nextMismatch,first_mismatch_from_disagreement hQ]
  split_ifs <;> simp [EpisodeEndpoint.Scale.unmarkedEnd,hlo,not_lt.mpr hLate,restart]

end StarHeight.EarlyPlan.Program
