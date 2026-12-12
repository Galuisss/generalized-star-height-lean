module

public import StarHeight.AdvancedMail

@[expose] public section

namespace StarHeight.EarlyPlan.Program

open OAI.GeneralizedStarHeight LocalMarkers WordIntervals RightRegular
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint EpisodeCompetition EarlyState Params
open scoped Classical

variable {α M W : Type*} [Monoid M] [Fintype M] [AddCommGroup W] {g K r d N h : ℕ}
  (P : Program α W M g K r d N) (Q : Normalization α P.E.searches.d)

private theorem read_shift_short {f : ℤ → α} {q a i : ℤ} (hi : q-a ≤ i) :
    advanced f q a i = StreamShift.shift f (-a) i := by
  simp [advanced,StreamShift.shift,not_lt.mpr hi]

/-- Advancing the disagreement moves its adjustment seed by exactly the
removed number of complete turns. -/
theorem advanced_adjustedAnchor (H : P.E.Covariant) {f v : ℤ → α} {q a : ℤ}
    (hv : Function.Periodic v a) :
    P.E.adjustedAnchor (advanced f q a) v (q-a) = P.E.adjustedAnchor f v q-a := by
  have hAg : AgreesOn (advanced f q a) (StreamShift.shift f (-a)) (q-a) (q-a+P.E.adjustLength) :=
    fun i hi _ => read_shift_short hi
  have hShiftV : StreamShift.shift v (-a) = v := by
    funext i
    simpa only [StreamShift.shift,sub_neg_eq_add] using hv i
  have hShift := P.E.adjustedAnchor_translate f v q (-a) H.adjust
  rw [hShiftV] at hShift
  simp only [sub_eq_add_neg] at hAg ⊢
  simp only [adjustedAnchor,P.E.adjustmentSeed_congr hAg]
  exact hShift

/-- When complete turns are inserted after the visible head, all earlier
letters and the first mismatch test advance by the stated displacement. -/
theorem first_advanced {f v : ℤ → α} {l q a : ℤ} (ha : 0 ≤ a) (hl : l ≤ q-a)
    (hv : Function.Periodic v a) (hFirst : MarkerSearch.FirstAfter {i | f i ≠ v i} l q) :
    MarkerSearch.FirstAfter {i | advanced f q a i ≠ v i} l (q-a) := by
  have hPeriod := hv (q-a)
  rw [sub_add_cancel] at hPeriod
  refine ⟨?_,hl,?_⟩
  · change advanced f q a (q-a) ≠ v (q-a)
    rw [advanced,ite_eq_right (by omega : ¬ q-a < q-a),sub_add_cancel,←hPeriod]
    exact hFirst.1
  · intro i hi hi'
    by_contra! hn
    change advanced f q a i ≠ v i at hi
    rw [advanced,ite_eq_left hn] at hi
    have h := hFirst.2.2 i hi hi'
    omega

private theorem encoded_standard_iff (hNorm : ∀ v s, P.E.normalize v s = Q.normalize v s)
    (w : ShortStream α P.E.searches.d) (s : ℤ) :
    decide (P.E.normalize w.val s=s) = true ↔ (Q.phase w.template).isStandard (w.phase+s) := by
  rw [decide_eq_true_eq,hNorm,Q.normalize_eq_self_iff]

set_option maxHeartbeats 700000 in
/-- The row's finite flags recover the normalization change at its origin. -/
theorem encoded_normalization_difference (hNorm : ∀ v s, P.E.normalize v s = Q.normalize v s)
    (w : ShortStream α P.E.searches.d) (f : ℤ → α) (s k a base q : ℤ) (ha : |a| ≤ h)
    (hPhase : (Q.phase w.template).all = false →
      w.phase+base ≡ (Q.phase w.template).choose (w.phase+s) [ZMOD (w.template.period:ℤ)]) :
    let H := P.encodeAdvanced (h := h) Q f w.val s k
    let R := P.advancedReading Q w f base q
    (H.row a).normalizedDifference H.originStandard R.period R.lead (R.residue a) =
      (P.E.normalize w.val (s+a)-(s+a))-(P.E.normalize w.val s-s) := by
  dsimp only
  rw [P.encodeAdvanced_row Q _ _ _ _ _ ha]
  let S := Q.phase w.template
  let t := s+a
  let x := Q.provisional w s
  let y := Q.provisional w t
  let p := ((Q.periodMod*Q.endpointMod).lcm w.template.period : ℕ)
  let row := P.encodeAdvancedRow Q f w.val s k a
  let b := (P.encodeAdvanced (h := h) Q f w.val s k).originStandard
  have hS : b = true ↔ S.isStandard (w.phase+s) := P.encoded_standard_iff Q hNorm w s
  have hT : row.standard = true ↔ S.isStandard (w.phase+t) := P.encoded_standard_iff Q hNorm w t
  have hx := Q.provisional_spec w s
  have hy := Q.provisional_spec w t
  have hp : (0:ℤ) < p := by
    exact_mod_cast Nat.lcm_pos (Nat.mul_pos Q.periodMod_pos Q.endpointMod_pos) w.template.period_pos
  have hWrap : row.wrapped = true ↔ y < x := by
    simp only [row,encodeAdvancedRow,wrapBit,dite_eq_left w.property,decide_eq_true_eq]
    rfl
  have hNormS : P.E.normalize w.val s-s = if b then 0 else x := by
    rw [hNorm,Q.normalize_eq_provisional w s,add_sub_cancel_left]
    by_cases hs : b = true
    · rw [ite_eq_left hs, ite_eq_left (show (Q.phase w.template).isStandard (w.phase+s) from hS.mp hs)]
    · rw [ite_eq_right hs, ite_eq_right (show ¬ (Q.phase w.template).isStandard (w.phase+s) from mt hS.mpr hs)]
  have hNormT : P.E.normalize w.val t-t = if row.standard then 0 else y := by
    rw [hNorm,Q.normalize_eq_provisional w t,add_sub_cancel_left]
    by_cases hs : row.standard = true
    · rw [ite_eq_left hs, ite_eq_left (show (Q.phase w.template).isStandard (w.phase+t) from hT.mp hs)]
    · rw [ite_eq_right hs, ite_eq_right (show ¬ (Q.phase w.template).isStandard (w.phase+t) from mt hT.mpr hs)]
  change row.normalizedDifference b p Q.lead ((P.advancedReading Q w f base q).residue a) = _
  by_cases hs : S.all = true
  · have h₀ := hS.mpr (Or.inl hs)
    have h₁ := hT.mpr (Or.inl hs)
    rw [hNormS,hNormT]
    simp only [AdvancedRow.normalizedDifference,h₀,h₁,ite_true,sub_zero]
  · have hAll : S.all = false := Bool.eq_false_iff.mpr hs
    have hResidue : (P.advancedReading Q w f base q).residue a = (y-x) % p :=
      Q.provisional_relative w s a (w.phase+base) (hPhase hAll)
    rw [hNormS,hNormT]
    exact row.normalizedDifference_correct b hp ⟨hx.1,hx.2.1⟩ ⟨hy.1,hy.2.1⟩ hWrap hResidue
      (fun hb => Int.ofNat_dvd_left.mpr (Q.provisional_standard_dvd w s hAll (hS.mp hb)))
      (fun ht => Int.ofNat_dvd_left.mpr (Q.provisional_standard_dvd w t hAll (hT.mp ht)))

set_option maxHeartbeats 700000 in
theorem encoded_first_compare (hLarge : 3*P.S.H ≤ h) (f v : ℤ → α) (s k u : ℤ)
    (hu : |u-s| ≤ P.S.H) :
    Compare (P.S.first P.A f) ((P.encodeAdvanced (h := h) Q f v s k).first P.S)
      P.S.positions u (-s) P.S.H := by
  let X : AdvancedHead h r := P.encodeAdvanced Q f v s k
  have hRange (t : ℤ) (ht : |t-u| ≤ 2*P.S.H) : |t-s| ≤ h := by
    rw [show t-s=(t-u)+(u-s) by ring]
    exact (abs_add_le ..).trans ((add_le_add ht hu).trans (by omega))
  refine ⟨P.S.nonneg,P.S.diameter,?_,rfl,fun _ _ _ _ => Iff.rfl,?_⟩
  · intro t ht
    change P.A.headFault f t ↔ (X.row (t + -s)).headFault = true
    rw [←sub_eq_add_neg,P.encodeAdvanced_row Q f v s k (t-s) (hRange t ht)]
    simp only [encodeAdvancedRow,add_sub_cancel,decide_eq_true_eq]
    rfl
  · intro l t ht hp _
    have hd : l + -s-(t + -s)=l-t := by ring
    have hEq (i : Fin 3) (j : Bool) : ((X.row (t-s)).reference i j).val =
        (((P.S.band i).read P.S.H f t j-t) % (2:ℤ)^r).toNat := by
      rw [P.encodeAdvanced_row Q f v s k (t-s) (hRange t ht)]
      simp only [encodeAdvancedRow,add_sub_cancel,finiteResidue]
    simp only [Scheme.first,Compact.scored,AdvancedHead.first,hd,Scheme.reference,dite_eq_left hp]
    apply shift_score
    simp only [←sub_eq_add_neg,add_sub_cancel_left]
    rw [hEq]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity : (2:ℤ)^r ≠ 0)),Int.emod_emod]

set_option maxHeartbeats 650000 in
theorem encoded_second_compare (f v : ℤ → α) (s k : ℤ)
    (R : AdvancedReading W) (q : ℤ)
    (hQ : R.disagreement+(P.E.normalize v s-s)=q-s)
    (hVote : ∀ t, |t-s| ≤ 2*P.S.H →
      (R.vote (P.encodeAdvanced (h := h) Q f v s k) (t-s) ↔ P.S.candidate P.A f t))
    (hDis : ∀ t, |t-s| ≤ 2*P.S.H → P.S.candidate P.A f t → (P.E.evaluate f t).disagreement = some q) :
    Compare (P.S.second P.A f) ((P.encodeAdvanced (h := h) Q f v s k).second R P.S)
      P.S.positions s (-s) P.S.H := by
  let X : AdvancedHead h r := P.encodeAdvanced Q f v s k
  refine ⟨P.S.nonneg,P.S.diameter,?_,rfl,fun _ _ _ _ => Iff.rfl,?_⟩
  · intro t ht
    change P.S.candidate P.A f t ↔ R.vote X (t + -s)
    exact (hVote t ht).symm
  · intro l t ht hp hpass
    have hd : l + -s-(t + -s)=l-t := by ring
    have hp' : P.S.candidate P.A f t := hpass
    have he : ((P.S.terminal P.A).evaluate f t).disagreement = some q := hDis t ht hp'
    have hr := X.disagreementResidue_correct (q := R.disagreement) (d := t-s)
      (α := P.E.normalize v s-s) (by simp only [X,encodeAdvanced,finiteResidue_val])
    simp only [Scheme.second,AdvancedHead.second,Compact.scored,hd,Scheme.secondaryRef,he,Option.getD_some]
    apply shift_score
    rw [show t + -s=t-s by ring,add_sub_cancel_left,hr,hQ,show q-s-(t-s)=q-t by ring,Int.emod_emod]


/-- The physical bounds for recovering a late, advanced secondary pairing. -/
structure AdvancedTransfer (f v : ℤ → α) (s k base q : ℤ) (h : ℕ) : Prop where
  normalizationBase : P.E.headBase f s = P.E.normalize v s
  templatePeriod : Function.Periodic v (base-P.E.headBase f s)
  clockPhase : P.E.clock (P.E.normalize v s-s) = 0
  range : 3*P.S.H ≤ h
  windows : P.EncodeWindows h s k
  before : k ≤ q-(base-P.E.headBase f s)
  restart : (P.E.evaluate (advanced f q (base-P.E.headBase f s)) s).regular = false
  head : ¬ P.E.headFault (advanced f q (base-P.E.headBase f s)) s
  contact : P.S.contact P.A (advanced f q (base-P.E.headBase f s)) s = none
  originUnmarked : P.E.η (advanced f q (base-P.E.headBase f s)) s = none
  originSeed : P.E.seed (advanced f q (base-P.E.headBase f s)) (P.E.center s) = some v
  continuation : AgreesOn (advanced f q (base-P.E.headBase f s)) v k (q-(base-P.E.headBase f s))
  seed : ∀ t, |t-s| ≤ 2*P.S.H →
    P.E.η (advanced f q (base-P.E.headBase f s)) t = none →
    P.E.seed (advanced f q (base-P.E.headBase f s)) (P.E.center t) = some v
  disagreement : ∀ t, |t-s| ≤ 2*P.S.H →
    P.E.η (advanced f q (base-P.E.headBase f s)) t = none → MarkerSearch.FirstAfter {i | advanced f q (base-P.E.headBase f s) i ≠ v i}
      (P.E.center t) (q-(base-P.E.headBase f s))
  gate : ∀ t, |t-s| ≤ 2*P.S.H → ∀ k' u m,
    P.S.contact P.A (advanced f q (base-P.E.headBase f s)) t = some (k',u) →
    P.E.η (advanced f q (base-P.E.headBase f s)) u = some m →
    P.E.scale.restartLength-19*P.E.scale.width ≤
      q-(base-P.E.headBase f s)-P.E.headBase (advanced f q (base-P.E.headBase f s)) u
  early : ∀ k t, k-s ∈ P.S.positions → k-t ∈ P.S.positions → s ≤ t+P.I

set_option maxHeartbeats 1750000 in
/-- The finite mail selects exactly the same late pair as the canonical
recursion on the advanced stream. -/
theorem decodeAdvanced_correct (H : P.E.Covariant) (hNorm : ∀ v s, P.E.normalize v s = Q.normalize v s)
    (w : ShortStream α P.E.searches.d) (f : ℤ → α) (s k base q : ℤ)
    (hPhase : (Q.phase w.template).all = false →
      w.phase+base ≡ (Q.phase w.template).choose (w.phase+s) [ZMOD (w.template.period:ℤ)])
    (B : P.AdvancedTransfer f w.val s k base q h) :
    let f' := advanced f q (base-P.E.headBase f s)
    P.decodeAdvanced Q (P.encodeAdvanced (h := h) Q f w.val s k) f w.val base q =
      (P.S.target P.A f' (P.middle f') s).map (fun z => (z.1-s,z.1-z.2)) := by
  let v := w.val
  let a := base-P.E.headBase f s
  let q' := q-a
  let f' := advanced f q a
  let X : AdvancedHead h r := P.encodeAdvanced Q f' v s k
  let R := P.advancedReading Q w f base q
  have hPre : AgreesOn f f' s k := fun i _ hi => (ite_eq_left (hi.trans_le B.before)).symm
  have hMail : P.encodeAdvanced (h := h) Q f v s k = X := P.encodeAdvanced_local Q B.windows hPre
  have hDist (t : ℤ) (ht : |t-s| ≤ h) : R.distance X (t-s) = q'-P.E.normalize v t := by
    have hh : (X.row (t-s)).normalizedDifference X.originStandard R.period R.lead (R.residue (t-s)) =
        (P.E.normalize v (s+(t-s))-(s+(t-s)))-(P.E.normalize v s-s) :=
      P.encoded_normalization_difference Q hNorm w f' s k (t-s) base q ht hPhase
    unfold AdvancedReading.distance
    rw [hh,add_sub_cancel]
    dsimp only [R,advancedReading,q',a]
    rw [B.normalizationBase]
    ring
  have hAdjust : P.E.adjustedAnchor f' v q' = P.E.adjustedAnchor f v q-a := P.advanced_adjustedAnchor H B.templatePeriod
  have hClock (t : ℤ) : R.clock (R.disagreement-(t-s)+R.adjustment-R.lag) ∈ R.bad ↔
      P.E.clock (P.E.adjustedAnchor f' v q'-(t+P.E.lag)) ∈ P.E.badClock := by
    simp only [R,advancedReading,hAdjust,a,B.normalizationBase]
    rw [show P.E.adjustedAnchor f v q-(base-P.E.normalize v s)-(t+P.E.lag) =
      (P.E.normalize v s-s)+(q-base-(t-s)+(P.E.adjustedAnchor f v q-q)-P.E.lag) by ring,
      map_add,B.clockPhase,zero_add]
  have H0 := P.S.nonneg
  have hSmall : 2*P.S.H ≤ (h:ℤ) := by have := B.range; omega
  have hVote (t : ℤ) (ht : |t-s| ≤ 2*P.S.H) : R.vote X (t-s) ↔ P.S.candidate P.A f' t := by
    unfold AdvancedReading.vote
    rw [hDist t (ht.trans hSmall),hClock t]
    have hRow : X.row (t-s) = P.encodeAdvancedRow Q f' v s k (t-s) :=
      P.encodeAdvanced_row Q f' v s k (t-s) (ht.trans hSmall)
    rw [hRow]
    apply P.advanced_secondary _ (v := v) (q := q')
    · simp [encodeAdvancedRow]
    · simp [encodeAdvancedRow]
    · simp [encodeAdvancedRow]
    · simp [encodeAdvancedRow]
    · simp [encodeAdvancedRow]
    · exact B.seed t ht
    · exact B.disagreement t ht
    · exact B.gate t ht
  have hData (t : ℤ) (ht : |t-s| ≤ 2*P.S.H) (hc : P.S.candidate P.A f' t) :
      P.E.η f' t = none ∧ P.E.seed f' (P.E.center t) = some v ∧ (P.E.evaluate f' t).disagreement = some q' := by
    have hw : (P.E.searches.B-1)*P.E.searches.S ≤ 2*P.E.searches.d := P.geometry.sweep
    have hη := EarlyEnds.no_marker hw (Or.inr hc.1.1) hc.1.2
    have hv := B.seed t ht hη
    obtain ⟨q₀,_,hq,_,hd,_,_⟩ := DeepKeep.unmarked_regular_data hη hv hc.1.1.1
    exact ⟨hη,hv,hd.trans (congrArg some (MarkerSearch.firstAfter_unique (mismatch_found hq).1 (B.disagreement t ht hη)))⟩
  have hChart : P.RelativeChart f' s (X.first P.S) (X.second R P.S) (R.middle X) := by
    refine ⟨P.encoded_first_compare Q B.range f' v s k,?_,?_⟩
    · apply P.encoded_second_compare Q f' v s k R q' _ hVote (fun t ht hc => (hData t ht hc).2.2)
      change q-base+(P.E.normalize v s-s)=q'-s
      rw [show q'=q-(base-P.E.headBase f s) from rfl,B.normalizationBase]
      ring
    · intro k₀ t hk ht hc
      have hNear : |t-s| ≤ P.S.H := by
        have h := P.S.diameter _ hk _ ht
        rwa [show k₀-s-(k₀-t)=t-s by ring] at h
      have ht' := hNear.trans (by omega : P.S.H ≤ 2*P.S.H)
      obtain ⟨hη,hSeed,hDis⟩ := hData t ht' hc
      have hRow := P.encodeAdvanced_row Q f' v s k (t-s) (ht'.trans hSmall)
      have hEarly := B.early k₀ t hk ht
      have hBefore : k ≤ q' := B.before
      have hPure : AgreesOn f' v (t+P.I) k ↔ AgreesOn f' v (t+P.I) q' := by
        constructor
        · intro hh i hi hi'
          by_cases hc : i < k
          · exact hh i hi hc
          · exact B.continuation i (le_of_not_gt hc) hi'
        · intro hh i hi hi'
          exact hh i hi (hi'.trans_le hBefore)
      unfold AdvancedReading.middle Program.middle
      rw [hRow,hDist t (ht'.trans hSmall)]
      constructor
      · rintro ⟨_,_,v',q₀,hv',hq₀,hdist,hnear,hpur⟩
        obtain rfl := Option.some.inj (hSeed.symm.trans hv')
        obtain rfl := Option.some.inj (hDis.symm.trans hq₀)
        have hdist' : 65*R.scale.restartLength ≤ 100*(q'-P.E.normalize v t) := hdist
        simpa [encodeAdvancedRow,hEarly,hPure,hnear,hpur] using hdist'
      · intro hh
        simp only [encodeAdvancedRow,add_sub_cancel,decide_eq_true_eq,hEarly,true_and] at hh
        exact ⟨hc.1.1,hη,v,q',hSeed,hDis,hh.2.2,hh.1,hPure.mp hh.2.1⟩
  have hIneligible : ¬ P.S.eligible P.A f' s := by
    rintro (hh | hh)
    · exact B.head hh
    · exact Bool.false_ne_true (B.restart.symm.trans hh.1.1.1)
  have hTarget := hChart.target P hIneligible B.contact
  dsimp only
  rw [hMail,decodeAdvanced,dite_eq_left w.property]
  change (X.target R P.S).map (fun pair => (pair.1,pair.1-pair.2)) = _
  rw [AdvancedHead.target,hTarget,Option.map_map]
  apply congrArg (fun change => (P.S.target P.A f' (P.middle f') s).map change)
  funext pair
  dsimp only [Function.comp_apply]
  rw [sub_sub_sub_cancel_right]


end StarHeight.EarlyPlan.Program
