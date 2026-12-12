module

public import StarHeight.AdvancedMailCorrect

@[expose] public section

namespace StarHeight.EarlyPlan.Program

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint EpisodeCompetition DeepHead
open scoped Classical

variable {α M W : Type*} [Monoid M] [Fintype M] [AddCommGroup W] {g K r d N h : ℕ}
  (P : Program α W M g K r d N)

private theorem compare_encode_origin {f f' : ℤ → α} {s k : ℤ}
    (V : P.EncodeWindows h s k) (he : AgreesOn f f' s k) :
    Compare (P.S.first P.A f) (P.S.first P.A f') P.S.positions s 0 P.S.H := by
  have hs : |s-s| ≤ h := by simp
  have hw := V.visible s hs
  apply P.S.first_compare P.A
  · intro t ht
    rw [add_zero]
    have hspan : 0 ≤ P.A.span := V.span
    apply P.A.headFault_congr hspan (hw.searches t ht) he
    exact V.localFault _ _ he t (ht.trans (by omega))
  · intro i t j ht
    rw [add_zero,add_zero]
    exact ((P.S.band i).read_congr _ P.S.nonneg (hw.band i t ht) he j).symm

set_option maxHeartbeats 1000000 in
/-- A genuine late, unmarked sender supplies all the physical facts used by
the encoded contest. The only displaced disagreements considered are those
whose first terminal marker is absent. -/
theorem AdvancedTransfer.of_sender {f v : ℤ → α} {s k base q P₀ : ℤ}
    {legal : (ℤ → α) → ℤ → Prop} {Δ : Set ℤ} {middle : Bool}
    (B : Sender P.E f v legal Δ P.I s P₀ none middle)
    (hK : k = P.E.normalize v s+P₀) (hNoContact : P.S.contact P.A f s = none)
    (hQ : MarkerSearch.FirstAfter {i | f i ≠ v i} k q)
    (aCount : ℕ) (hBase : base = P.E.normalize v s+(aCount:ℤ)*N)
    (hPeriod : Function.Periodic v ((aCount:ℤ)*N))
    (hClock : P.E.clock (P.E.normalize v s-s) = 0)
    (hLate : P.E.scale.upper ((q-base)%P.E.scale.modulus) ≤ q-base ∧ q-base < P.E.scale.stop)
    (hBefore : k ≤ q-(aCount:ℤ)*N)
    (hRange : 3*P.S.H ≤ h) (hV : P.EncodeWindows h s k)
    (hOverlap : (P.E.searches.d:ℤ)^2+2*P.S.H ≤ P.E.searches.K)
    (hWidth : 3*P.S.H+P.E.normalizationBound ≤ P.E.scale.width)
    (hSlots : ∀ a ∈ P.S.positions, 0 ≤ a ∧ a ≤ P.I) :
    P.AdvancedTransfer f v s k base q h := by
  have hHeadBase : P.E.headBase f s = P.E.normalize v s := by simp [headBase,B.no_marker,B.seed]
  have hShift : base-P.E.headBase f s=(aCount:ℤ)*N := by rw [hBase,hHeadBase]; ring
  let a := base-P.E.headBase f s
  let q' := q-a
  let f' := advanced f q a
  have ha : 0 ≤ a := by dsimp only [a]; rw [hShift]; positivity
  have hPeriod' : Function.Periodic v a := by dsimp only [a]; rw [hShift]; exact hPeriod
  have hBefore' : k ≤ q' := by dsimp only [q',a]; rwa [hShift]
  have he : AgreesOn f f' s k := fun i _ hi => (ite_eq_left (hi.trans_le hBefore')).symm
  have hH := P.S.nonneg
  have hSpan : 0 ≤ P.A.span := hV.span
  have hBound : P.E.Bounds := P.geometry.bounds
  have h0 : |s-s| ≤ h := by simp
  have hV₀ := hV.visible s h0
  have hT := hV₀.searches s (by simpa using (show 0 ≤ 2*P.S.H by omega)) 0 (by simpa using hSpan)
  rw [add_zero] at hT
  have hCenter : P.E.center s ≤ k := by
    have hh : P.E.center s+P.E.searches.K ≤ k := hT.2.2.2
    omega
  have hCmp := P.compare_encode_origin hV he
  have hHead : ¬ P.E.headFault f' s := by
    have hh := hCmp.eligibility s (by simpa using (show 0 ≤ 2*P.S.H by omega))
    rw [add_zero] at hh
    exact mt hh.mpr B.good_head
  have hc := hCmp.contact (P.S.C.placed_four P.S.move)
  have hc' : P.S.contact P.A f' s = none := by
    change P.S.contact P.A f' (s+0) = (P.S.contact P.A f s).map _ at hc
    simpa only [add_zero,hNoContact,Option.map_none] using hc
  have hRootη : P.E.η f' s = none := ((P.A.searches.searches_congr hT he).1).symm.trans B.no_marker
  have hRootSeed : P.E.seed f' (P.E.center s) = some v := by
    have hSeed := P.E.seed_congr (z := P.E.center s) (fun i hi hi' => he i (hT.2.2.1.trans hi) (hi'.trans_le hT.2.2.2))
    exact hSeed.symm.trans B.seed
  have hPure : AgreesOn f v (P.E.center s) k := by
    rw [hK]
    exact B.continuation
  have hF : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q := by
    refine ⟨hQ.1,hCenter.trans hQ.2.1,?_⟩
    intro i hi hli
    by_cases hh : k ≤ i
    · exact hQ.2.2 i hi hh
    · exact (hi (hPure i hli (by omega))).elim
  have hFirst := first_advanced ha (hCenter.trans hBefore') hPeriod' hF
  have rq : q'-P.E.normalize v s=q-base := by dsimp only [q',a]; rw [hHeadBase]; ring
  have hBounded : q' < P.E.normalize v s+P.E.scale.stop := by omega
  have hNext : P.E.nextMismatch f' v (P.E.center s) (P.E.normalize v s) = some q' :=
    MarkerSearch.search_some.mpr ⟨hFirst,by omega⟩
  have hEndNone : P.E.scale.unmarkedEnd (P.E.normalize v s) q' = none := by
    have hπ : 0 < P.E.scale.width := hBound.width_pos
    have hn : ¬ q'-P.E.normalize v s < P.E.scale.upper ((q'-P.E.normalize v s)%P.E.scale.modulus) := by
      rw [rq]
      exact not_lt.mpr hLate.1
    have hl : ¬ q'-P.E.normalize v s < P.E.scale.lower ((q'-P.E.normalize v s)%P.E.scale.modulus) := by
      have hh : P.E.scale.lower ((q'-P.E.normalize v s)%P.E.scale.modulus) <
          P.E.scale.upper ((q'-P.E.normalize v s)%P.E.scale.modulus) := by unfold EpisodeEndpoint.Scale.lower EpisodeEndpoint.Scale.upper; omega
      omega
    simp only [EpisodeEndpoint.Scale.unmarkedEnd,hl,hn,ite_false]
  have hRestart : (P.E.evaluate f' s).regular = false := by
    simp only [evaluate,hRootη,hRootSeed,unmarked,hNext,hEndNone]
    rfl
  have hSeeds (t : ℤ) (ht : |t-s| ≤ 2*P.S.H) (hη : P.E.η f' t = none) :
      P.E.seed f' (P.E.center t) = some v := by
    obtain ⟨w,hw⟩ := P.E.seed_of_no_marker hη
    have hDist : |P.E.center s-P.E.center t|=|t-s| := by
      rw [show P.E.center s-P.E.center t = -(t-s) by unfold center; ring,abs_neg]
    have hg : (P.E.searches.d:ℤ)^2 ≤ P.E.searches.K-|P.E.center s-P.E.center t| := by rw [hDist]; omega
    exact (P.E.overlap_seeds hRootSeed hw hg) ▸ hw
  refine ⟨hHeadBase,hPeriod',hClock,hRange,hV,hBefore',hRestart,hHead,hc',hRootη,hRootSeed,?_,hSeeds,?_,?_,?_⟩
  · intro i hi hi'
    change advanced f q a i = v i
    rw [advanced,ite_eq_left hi']
    by_contra hh
    have h := hQ.2.2 i hh hi
    omega
  · intro t ht hη
    have hWindow := hV₀.searches t ht 0 (by simpa using hSpan)
    rw [add_zero] at hWindow
    have hC : P.E.center t ≤ k := by have hh : P.E.center t+P.E.searches.K ≤ k := hWindow.2.2.2; omega
    have hS := (P.E.seed_spec.mp (hSeeds t ht hη)).2
    refine ⟨hFirst.1,hC.trans hBefore',?_⟩
    intro i hi hi'
    by_cases hh : P.E.center s ≤ i
    · exact hFirst.2.2 i hi hh
    · have hDt : |P.E.center s-P.E.center t|=|t-s| := by
        rw [show P.E.center s-P.E.center t = -(t-s) by unfold center; ring,abs_neg]
      have hDelta := (abs_le.mp (show |P.E.center s-P.E.center t| ≤ 2*P.S.H by rwa [hDt])).2
      exact (hi (hS i hi' (by have := sq_nonneg (P.E.searches.d:ℤ); omega))).elim
  · intro t ht l u m hc hm
    have hPair : P.contactOrigin f' t = some u := by
      rw [contactOrigin,show P.S.contact P.A f' t = some (l,u) from hc]
      rfl
    have hNear := (P.contactOrigin_spec hPair).2.1
    have hU : |u-s| ≤ 3*P.S.H := by
      rw [show u-s=(u-t)+(t-s) by ring]
      exact (abs_add_le ..).trans ((add_le_add hNear ht).trans (by omega))
    have hNorm := (hBound.normalization v s).1
    have hπ : 0 < P.E.scale.width := hBound.width_pos
    have hr := (DeepActual.upper_ge_minimum hBound (q-base)).trans hLate.1
    have hQlate : P.E.scale.restartLength-20*P.E.scale.width ≤ q'-(s+(P.E.normalize v s-s)) := by
      have he : s+(P.E.normalize v s-s)=P.E.normalize v s := by ring
      rw [he,rq]
      exact hr
    have hBaseU : P.E.headBase f' u ≤ u-2*P.E.scale.width := by
      rw [EarlyEnds.headBase_marked hm]
      exact (DeepHead.marked_base_bounds P.E hBound (f := f') (h := u) (m := m)).2.le
    exact advanced_marked_gate hU hWidth (by omega) hQlate hBaseU
  · intro k₀ t hk ht
    have h₁ := hSlots _ hk
    have h₂ := hSlots _ ht
    omega

end StarHeight.EarlyPlan.Program
