module

public import StarHeight.EarlyCoverage

/-! Successful early pairings have the same physical endpoint, including
the case where a regular origin is deleted by a marked contact. -/

@[expose] public section

namespace StarHeight.EarlyEnds
open OAI.GeneralizedStarHeight LocalMarkers MarkerSearch
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint DeepActual DeepStop DeepKeep

variable {α W : Type*} [AddCommGroup W] {A : Parameters α W} {s t q m : ℤ} {f v : ℤ → α}

theorem headBase_marked (hη : A.η f t = some m) :
    A.headBase f t = (A.marked f t m).base := by
  unfold headBase marked
  simp only [hη]
  cases A.adjustmentSeed f (m+A.auxiliary) <;> rfl

theorem same_marked_exception (H : A.Bounds)
    (hW : (A.searches.B - 1) * A.searches.S ≤ 2 * A.searches.d)
    (hs : Secondary A f s) (ht : A.η f t = some m)
    (hq : (A.evaluate f s).disagreement = some q)
    (hgate : A.scale.restartLength - 19*A.scale.width ≤ q - A.headBase f t)
    (hnear : |t-s| + A.normalizationBound ≤ A.scale.width)
    (haux : A.center s ≤ m + A.auxiliary)
    (hspace : m+A.auxiliary+A.adjustLength ≤ s - A.normalizationBound +
      A.scale.restartLength - 23*A.scale.width) :
    (A.evaluate f s).ending = q+15*A.scale.width ∧
    (A.evaluate f t).ending = q+15*A.scale.width ∧
    ∃ v, A.seed f (A.center s) = some v ∧ A.adjustmentSeed f (m+A.auxiliary) = some v := by
  obtain ⟨v,q',b,_,hv,hq',hb,hd,he⟩ := secondary_anchor hW hs
  obtain rfl := Option.some.inj (hd.symm.trans hq)
  have hg := headBase_marked ht
  rw [hg] at hgate
  have hmark := DeepHead.marked_base_bounds A H (f := f) (h := t) (m := m)
  have hnorm := H.normalization v s
  have hπ := H.width_pos
  have hθ := abs_le.mp (show |t-s| ≤ A.scale.width - A.normalizationBound by omega)
  have hlow : A.scale.restartLength-23*A.scale.width ≤ q'-A.normalize v s := by omega
  have hhi := regular_distance_upper H hb
  have hstop : q' < (A.marked f t m).base + A.scale.stop := by unfold Scale.stop;omega
  have ⟨hf,_,hmin⟩ := (mismatch_found hq').1
  have hagree : AgreesOn f v (A.center s) q' :=
    fun i hi hi' => by_contra fun h => (not_le.mpr hi') (hmin i h hi)
  have hseed : A.adjustmentSeed f (m+A.auxiliary) = some v :=
    (A.adjustmentSeed_spec).mpr ⟨(A.seed_spec.mp hv).1,fun i hi hi' => hagree _ (by omega) (by omega)⟩
  refine ⟨?_,?_,v,hv,hseed⟩
  · rw [he]
    have := lower_lt_two_before_upper H (q'-A.normalize v s)
    unfold Scale.unmarkedEnd at hb
    rw [ite_eq_right (by omega)] at hb
    split at hb
    · exact (Option.some.inj hb).symm
    contradiction
  · rw [A.evaluate_marked ht]
    have hb' := DeepHead.marked_base_eq_of_auxiliary A (h := t) hseed
    have he' : A.nextMismatch f v (m+A.auxiliary) (A.marked f t m).base = some q' := by
      apply search_some.mpr
      exact ⟨⟨hf,by omega,fun i hi h => hmin i hi (by omega)⟩,by omega⟩
    rw [hb'] at he' hgate hstop
    simp only [marked,hseed,Option.map_some,Option.getD_some,Option.bind_some,he',
      Scale.markedEnd]
    exact ite_eq_left ⟨by omega,by omega⟩

end StarHeight.EarlyEnds

namespace StarHeight.EarlyPlan.Scheme
open EpisodeTerminal EpisodeTerminal.Parameters EarlyEnds DeepStop EpisodeCompetition

variable {α M W : Type*} [AddCommGroup W] [Fintype M] {g K r : ℕ}
  (S : Scheme α M g K r) (A : Parameters α W)

structure MatchBounds : Prop where
  bounds : (S.terminal A).Bounds
  sweep : (A.searches.B - 1) * A.searches.S ≤ 2 * A.searches.d
  near : S.H + A.normalizationBound ≤ A.scale.width
  overlap : (A.searches.d:ℤ)^2 + S.H ≤ A.searches.K
  auxiliary : A.center 0 + S.H ≤
    A.center 0 - (A.searches.d + (A.searches.B-1)*A.searches.S) + A.auxiliary
  room : S.H + A.center 0 + (A.searches.d + (A.searches.B-1)*A.searches.S) +
    A.auxiliary + A.adjustLength ≤ -A.normalizationBound+A.scale.restartLength-23*A.scale.width

open OAI.GeneralizedStarHeight in
theorem MatchBounds.space (H : S.MatchBounds A) {s t m : ℤ} {f : ℤ → α}
    (h : |t-s| ≤ S.H) (hm : A.η f t = some m) :
    A.center s ≤ m + A.auxiliary ∧ m+A.auxiliary+A.adjustLength ≤
      s - A.normalizationBound+A.scale.restartLength-23*A.scale.width := by
  have he := ((EndSearch.search_some A.searches.B_pos A.searches.S_nonneg).mp hm).1
  have hb := abs_le.mp (he.2.trans (EndSearch.width_bounds A.searches.B_pos A.searches.S_nonneg).2)
  have := abs_le.mp h
  have hroom := H.room
  have haux := H.auxiliary
  unfold Parameters.center at hb hroom haux ⊢
  omega

theorem same_end (H : S.MatchBounds A) {s k t : ℤ} {f : ℤ → α}
    (hs : SkippedAt (S.terminal A) f s) (hp : k-s ∈ S.positions) (h : S.accepts A f k t) :
    ((S.terminal A).evaluate f s).ending = ((S.terminal A).evaluate f t).ending := by
  let E := S.terminal A
  have hnear : |t-s| ≤ S.H := by
    have hh := S.diameter _ hp _ (S.accepts_offset A f h)
    rwa [show k-s-(k-t) = t-s by ring] at hh
  have hgap : |t-s| + E.normalizationBound ≤ E.scale.width :=
    (add_le_add_left hnear _).trans H.near
  have hover : (E.searches.d:ℤ)^2 ≤ E.searches.K - |E.center s - E.center t| := by
    rw [show E.center s - E.center t = -(t-s) by unfold center;ring,abs_neg]
    exact le_sub_iff_add_le.mpr ((add_le_add_right hnear _).trans H.overlap)
  by_cases hel : S.eligible A f s
  · rw [S.true_origin A f h hp hel]
  have hh : ¬E.headFault f s := fun he => hel (.inl he)
  rcases hs with hrest|hex
  · have hη := no_marker (A := E) H.sweep (.inl hrest) hh
    cases hc : S.contact A f s with
    | none =>
      have ht : S.candidate A f t := (S.no_contact_pair A f h hp hel hc).selected.passes.eligible
      have hbase : E.contactBase f s = none := by change (S.terminal A).contactBase f s = _;rw [S.contact_value,hc];rfl
      rw [abs_sub_comm] at hover
      obtain ⟨_,_,_,_,_,_,_,he⟩ := common_second H.bounds H.sweep hrest hh hbase ht.1 hover hgap
      exact he
    | some kh =>
      obtain ⟨_,ht⟩ := S.contact_pair A f h hp hel hc
      have ht' : E.headFault f t := by
        rw [ht]
        exact (selectedContact_some hc).2.passes.eligible
      have hbase : E.contactBase f s = some (E.headBase f t) := by
        change (S.terminal A).contactBase f s = _
        rw [S.contact_value,hc,ht]
        rfl
      cases hm : E.η f t with
      | none => exact shared_unmarked H.bounds hrest hh hη hm ht' hbase hover hgap
      | some m =>
        obtain ⟨v,hv⟩ := E.seed_of_no_marker hη
        obtain ⟨ha,hb⟩ := MatchBounds.space S A H (f := f) hnear hm
        have hnorm := (H.bounds.normalization v s).1
        have hπ := H.bounds.width_pos
        apply shared_marked H.bounds hrest hh hη hm hv hbase hgap ha
        change m+E.auxiliary+E.adjustLength ≤ s-E.normalizationBound+E.scale.restartLength-23*E.scale.width at hb
        change s-E.normalizationBound ≤ E.normalize v s at hnorm
        change 0 < E.scale.width at hπ
        change m+E.auxiliary+E.adjustLength ≤ E.normalize v s+E.scale.restartLength-20*E.scale.width
        omega
  · have hsec : Secondary E f s := ⟨hex,hh⟩
    have hd : S.deleted A f s := by_contra fun hn => hel (.inr ⟨hsec,hn⟩)
    obtain ⟨l,u,m,q,hc,hm,hq,hgate⟩ := hd
    obtain ⟨_,rfl⟩ := S.contact_pair A f h hp hel hc
    obtain ⟨ha,hb⟩ := MatchBounds.space S A H hnear hm
    obtain ⟨he,he',_⟩ := same_marked_exception H.bounds H.sweep hsec hm hq hgate hgap ha hb
    exact he.trans he'.symm

end StarHeight.EarlyPlan.Scheme
