module

public import StarHeight.EarlyPhysical
public import StarHeight.EpisodeEarlyMarked
public import StarHeight.DeepEvalLocal

@[expose] public section

namespace StarHeight.EarlyPlan.Program

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers RightRegular
open EpisodeOuter EpisodeTerminal EpisodeTerminal.Parameters EarlyState EpisodeEndpoint
open scoped Classical

variable {α M W : Type*} [Monoid M] [Fintype M] [AddCommGroup W] {g K r d N j B : ℕ} [NeZero j]
  (P : Program α W M g K r d N) (S : Sources α j B)
  (C : ClockTests (Tag M j B) W) (β : (Fin j → Entry M) → V M)

/-- At a first-family origin the pure continuation, the standard phase and
its disagreement are determined by the terminal result. -/
theorem first_result_seed {f v : ℤ → α} {s q : ℤ} (hh : P.E.headFault f s)
    (hSeed : (P.E.evaluate f s).seed = some v) (hQ : (P.E.evaluate f s).disagreement = some q)
    (hStd : ∀ v a, P.E.normalize v (P.E.normalize v a) = P.E.normalize v a) :
    DeepCross.ShortPeriod P.E.searches.d v ∧ f q ≠ v q ∧
      P.E.normalize v (P.E.evaluate f s).base = (P.E.evaluate f s).base := by
  cases hm : P.E.η f s with
  | some m =>
    rw [P.E.evaluate_marked hm] at hSeed hQ ⊢
    change P.E.adjustmentSeed f (m+P.E.auxiliary) = some v at hSeed
    simp only [marked,hSeed,Option.map_some,Option.getD_some,Option.bind_some] at hQ ⊢
    exact ⟨(P.E.adjustmentSeed_spec.mp hSeed).1,(mismatch_found hQ).1.1,hStd _ _⟩
  | none =>
    obtain ⟨w,hw,hEval⟩ := P.E.evaluate_unmarked hm
    have hBase : (P.E.evaluate f s).base = P.E.normalize w s := by
      rw [←P.headBase_at_fault hh]
      simp [headBase,hm,hw]
    have hFields : (P.E.evaluate f s).seed = some w ∧
        (P.E.evaluate f s).disagreement = P.E.nextMismatch f w (P.E.center s) (P.E.normalize w s) := by
      rw [hEval]
      cases hq : P.E.nextMismatch f w (P.E.center s) (P.E.normalize w s) with
      | none => simp [unmarked,hq,restart,hh]
      | some q₀ => cases hb : P.E.scale.unmarkedEnd (P.E.normalize w s) q₀ <;> simp [unmarked,hq,hb,restart,hh]
    obtain rfl := Option.some.inj (hFields.1.symm.trans hSeed)
    exact ⟨(P.E.seed_spec.mp hw).1,(mismatch_found (hFields.2.symm.trans hQ)).1.1,by rw [hBase,hStd]⟩

/-- Eligibility makes the early frame either a first-family or an undeleted
second-family frame. -/
theorem eligible_frame {f : ℤ → α} {s : ℤ} (hs : P.S.eligible P.A f s) (hh : ¬P.E.headFault f s) :
    frame (S.plan P.T P.E) P.T P.E C β P.contactOrigin f s = familyTwo (S.plan P.T P.E) P.T P.E C β f s := by
  have hCan : P.S.candidate P.A f s := hs.resolve_left hh
  apply familyTwo_no_contact _ _ _ _ _ hh
  intro h hc hUse
  rcases hUse with hRest | hMark
  · exact Bool.false_ne_true (hRest.symm.trans hCan.1.1.1)
  · obtain ⟨⟨k,t⟩,hkt,ha⟩ := Option.map_eq_some_iff.mp hc
    change t = h at ha
    subst t
    obtain ⟨_,_,_,hm,q,hq,hLate⟩ := hMark
    cases hη : P.E.η f h with
    | none => exact hm hη
    | some m => exact hCan.2 ⟨k,h,m,q,hkt,hη,hq,hLate⟩

/-- Physical geometry needed by the early receiver. The completion is read
from its own standard phase using the same outer window schedule. -/
structure FrameWindows where
  modulus : 0 < B
  early : P.I = S.earlyEnd
  early_le : S.earlyEnd ≤ P.E.scale.width
  restart : 60*P.E.scale.width ≤ P.E.scale.restartLength
  adjustment : (P.E.adjustLength : ℤ) ≤ 2*P.E.scale.width
  standard : ∀ v a, P.E.normalize v (P.E.normalize v a) = P.E.normalize v a
  terminal_comp : ∀ a, P.E.searches.Visible a (a+P.E.scale.restartLength-22*P.E.scale.width) (P.E.center a)
  outer_comp : ∀ a b, a+P.E.scale.restartLength-11*P.E.scale.width ≤ b → S.SuffixWindows P.E a a b
  outer_from_cut : ∀ f s k, k-s ∈ P.S.positions → S.SuffixWindows P.E s k (P.E.evaluate f s).ending
  anchors : ∀ s d, s+19*P.E.scale.width ≤ d → S.AnchorOrder s d
  contest : ∀ f s k, k-s ∈ P.S.positions → P.S.Window P.A s k (P.E.evaluate f s).ending

theorem marked_frame_conditions (H : FrameWindows P S)
    (hLag : S.lag = P.E.lag)
    (hWide : (P.E.searches.B-1)*P.E.searches.S+P.S.H ≤ 2*P.E.searches.d)
    (hGood : ∀ z ∉ P.E.badClock, C.offChoice z = none)
    {f : ℤ → α} {s h : ℤ} (hc : P.contactOrigin f s = some h) (hm : MarkedException P.E f s h) :
    rho (S.plan P.T P.E) P.T P.E C β f h = 0 ∧
    C.offChoice (P.E.clock ((P.E.evaluate f s).anchor-(S.plan P.T P.E).referenceOrigin s)) = none ∧
    ∀ a, (S.plan P.T P.E).mainAnchors f s = some a → a (Fin.last j) ≤ (P.E.evaluate f s).ending-tailWidth P.E := by
  have H₀ : P.E.Bounds := P.geometry.bounds
  have hπ := H₀.width_pos
  refine ⟨P.marked_contact_rho_zero S C β hc hm H.standard (fun a => ?_),
    hGood _ (P.marked_contact_clock S hc hm hWide hLag),?_⟩
  · exact CanonicalEpisodes.Parameters.Visible.mono P.E.searches (H.terminal_comp a) le_rfl (by omega)
  · intro a ha
    have hLen := (P.E.length_bounds H₀ f s).1
    have hEnd : s+19*P.E.scale.width ≤ (P.E.evaluate f s).ending-tailWidth P.E := by
      unfold tailWidth
      omega
    exact (S.anchors_order P.T P.E H.modulus (H.anchors _ _ hEnd) a ha).2.2


theorem rho_read (H : FrameWindows P S) {f f' : ℤ → α} {t k b : ℤ}
    (hh : P.E.headFault f t) (hEnd : (P.E.evaluate f t).ending = b)
    (hEval : P.E.evaluate f t = P.E.evaluate f' t)
    (hEarly : k ≤ (P.E.evaluate f t).base+5*P.E.scale.width)
    (hU : (P.E.evaluate f t).base+40*P.E.scale.width ≤ b) (he : AgreesOn f f' k b) :
    rho (S.plan P.T P.E) P.T P.E C β f t = rho (S.plan P.T P.E) P.T P.E C β f' t := by
  let base := (P.E.evaluate f t).base
  let dₑ := b-tailWidth P.E
  have H₀ : P.E.Bounds := P.geometry.bounds
  have hπ : 0 < P.E.scale.width := H₀.width_pos
  have hLong : 60*P.E.scale.width ≤ P.E.scale.restartLength := H.restart
  change k ≤ base+5*P.E.scale.width at hEarly
  have hdb : dₑ ≤ b := by dsimp [dₑ,tailWidth]; omega
  apply rho_congr hEval
  intro v q hv hq hb hlo hhi
  obtain ⟨hShort,hDis,hStd⟩ := P.first_result_seed hh hv hq H.standard
  change P.E.scale.restartLength-22*P.E.scale.width ≤ q-base at hlo
  have hEnd' : b = q+15*P.E.scale.width := hEnd.symm.trans hb
  have hQ : k ≤ q := by omega
  have hVis : P.E.searches.Visible base q (P.E.center base) :=
    CanonicalEpisodes.Parameters.Visible.mono P.E.searches (H.terminal_comp base) le_rfl (by omega)
  have hWin : S.SuffixWindows P.E base base b := H.outer_comp base b (by omega)
  have hD : base+19*P.E.scale.width ≤ dₑ := by dsimp [dₑ,tailWidth]; omega
  exact completedCorrection_congr_at_end H₀ H.modulus H.adjustment hVis hShort hStd hDis
    hlo hhi hEnd' hQ he hWin (H.anchors _ _ hD) (by omega) hdb hU


set_option maxHeartbeats 1000000 in
theorem eligible_frame_read_of_windows (H : FrameWindows P S)
    {f f' : ℤ → α} {s k : ℤ}
    (hs : k-s ∈ P.S.positions) (hs' : P.S.eligible P.A f s)
    (he : AgreesOn f f' k (P.E.evaluate f s).ending) :
    frame (S.plan P.T P.E) P.T P.E C β P.contactOrigin f s =
      frame (S.plan P.T P.E) P.T P.E C β P.contactOrigin f' s := by
  let A := S.plan P.T P.E
  let R := P.E.evaluate f s
  let b := R.ending
  let dₑ := b-tailWidth P.E
  have H₀ : P.E.Bounds := P.geometry.bounds
  have hπ := H₀.width_pos P.E
  have hw := H.contest f s k hs
  have hNear : |s-s| ≤ 2*P.S.H := by simp; have := P.S.nonneg; omega
  have hFault : P.E.headFault f s ↔ P.E.headFault f' s := by
    have h := (hw.first he hNear).eligibility s hNear
    change P.E.headFault f s ↔ P.E.headFault f' (s+0) at h
    simpa only [add_zero] using h
  have hCan := hw.candidate P.geometry he hNear
  have hs'' : P.S.eligible P.A f' s := hs'.imp hFault.mp hCan.mp
  have hSuf := H.outer_from_cut f s k hs
  have hKI : k ≤ s+P.I := by rw [H.early]; have := hSuf.early.1; omega
  have hEval : P.E.evaluate f s = P.E.evaluate f' s := (P.window_read hw he rfl hKI).1
  have hLen : P.E.scale.restartLength-11*P.E.scale.width ≤ b-s := P.E.length_bounds H₀ f s |>.1
  have hLong : 60*P.E.scale.width ≤ P.E.scale.restartLength := H.restart
  have hEarly : S.earlyEnd ≤ P.E.scale.width := H.early_le
  have hD : s+19*P.E.scale.width ≤ dₑ := by dsimp [dₑ,tailWidth]; omega
  have hkd : k ≤ dₑ := by rw [H.early] at hKI; omega
  have hdb : dₑ ≤ b := by dsimp [dₑ,tailWidth]; omega
  have hOrder := H.anchors s dₑ hD
  by_cases hh : P.E.headFault f s
  · rw [frame_familyOne A P.T P.E C β hh, frame_familyOne A P.T P.E C β (hFault.mp hh)]
    let u := R.base+40*P.E.scale.width
    have hGeo := P.common_geometry S hh (by simpa using P.S.nonneg) hEarly hLong (rfl : b=b)
    have hU : u ≤ b := hGeo.2.1
    have hKu : k ≤ u := hkd.trans hGeo.2.2
    have hBase : s-3*P.E.scale.width-P.E.normalizationBound ≤ R.base := by
      rw [←P.headBase_at_fault hh]
      exact (P.E.headBase_bounds H₀ f s).1
    have hUpper : P.E.normalizationBound ≤ P.E.scale.width := H₀.bound_le_width
    have hkBase : k ≤ R.base+5*P.E.scale.width := by
      have hn := H₀.bound_le_width
      rw [H.early] at hKI
      omega
    have hρ := P.rho_read S C β H hh (rfl : R.ending=b) hEval hkBase hU he
    have hTail := commonTail_congr hEval hρ hKu (le_rfl : b ≤ b) he
    exact familyOne_congr H.modulus hSuf hEval hOrder hkd hdb hU he hρ hTail
  · rw [P.eligible_frame S C β hs' hh, P.eligible_frame S C β hs'' (mt hFault.mpr hh)]
    exact familyTwo_congr H.modulus hSuf hEval hOrder hkd hdb le_rfl he

theorem frame_read_of_windows (H : FrameWindows P S)
    (hFrames : P.F = frame (S.plan P.T P.E) P.T P.E C β P.contactOrigin)
    {f f' : ℤ → α} {s k : ℤ}
    (hs : k-s ∈ P.S.positions) (hAccept : P.S.accepts P.A f k s)
    (he : AgreesOn f f' k (P.E.evaluate f s).ending) : P.F f s = P.F f' s := by
  rw [hFrames]
  exact P.eligible_frame_read_of_windows S C β H hs (P.S.accepts_eligible P.A f hAccept) he

theorem contact_use_of_skipped_ineligible {f : ℤ → α} {s t : ℤ}
    (hSkip : DeepStop.SkippedAt P.E f s) (hInel : ¬ P.S.eligible P.A f s)
    (hc : P.contactOrigin f s = some t) :
    (P.E.evaluate f s).regular = false ∨ MarkedException P.E f s t := by
  rcases hSkip with hR | hx
  · exact .inl hR
  have hh : ¬ P.E.headFault f s := fun h => hInel (.inl h)
  have hDel : P.S.deleted P.A f s := by
    by_contra hn
    exact hInel (.inr ⟨⟨hx,hh⟩,hn⟩)
  obtain ⟨k,u,m,q,hct,hm,hq,hgate⟩ := hDel
  have hu : u = t := by
    apply Option.some.inj
    simpa only [contactOrigin,hct,Option.map_some] using hc
  subst u
  exact .inr ⟨hx,hh,EarlyEnds.no_marker P.geometry.sweep (.inr hx) hh,
    fun h => by change P.E.η f t = some m at hm; rw [h] at hm; contradiction,q,hq,hgate⟩

set_option maxHeartbeats 1400000 in
theorem skipped_frame_read (H : FrameWindows P S) {f f' : ℤ → α} {s k : ℤ}
    (hs : k-s ∈ P.S.positions) (hSkip : DeepStop.SkippedAt P.E f s)
    (he : AgreesOn f f' k (P.E.evaluate f s).ending) :
    frame (S.plan P.T P.E) P.T P.E C β P.contactOrigin f s =
      frame (S.plan P.T P.E) P.T P.E C β P.contactOrigin f' s := by
  let A := S.plan P.T P.E
  let R := P.E.evaluate f s
  let b := R.ending
  let dₑ := b-tailWidth P.E
  have H₀ : P.E.Bounds := P.geometry.bounds
  have hπ : 0 < P.E.scale.width := H₀.width_pos
  have hUbound : 0 ≤ P.E.normalizationBound := H₀.bound_nonneg
  have hGap : P.S.H+P.E.normalizationBound ≤ P.E.scale.width := P.geometry.near
  have hLong : 60*P.E.scale.width ≤ P.E.scale.restartLength := H.restart
  have hEarly : S.earlyEnd ≤ P.E.scale.width := H.early_le
  have hLen : P.E.scale.restartLength-11*P.E.scale.width ≤ b-s := (P.E.length_bounds H₀ f s).1
  have hw := H.contest f s k hs
  have hNear : |s-s| ≤ 2*P.S.H := by simp; have := P.S.nonneg; omega
  have hFault : P.E.headFault f s ↔ P.E.headFault f' s := by
    have h := (hw.first he hNear).eligibility s hNear
    change P.E.headFault f s ↔ P.E.headFault f' (s+0) at h
    simpa only [add_zero] using h
  have hSuf := H.outer_from_cut f s k hs
  have hKI : k ≤ s+P.I := by rw [H.early]; exact hSuf.early.1
  have hEval : P.E.evaluate f s = P.E.evaluate f' s := (P.window_read hw he rfl hKI).1
  have hSkip' : DeepStop.SkippedAt P.E f' s := by
    unfold DeepStop.SkippedAt Parameters.exceptional at *
    simpa only [←hEval,←hFault] using hSkip
  have hD : s+19*P.E.scale.width ≤ dₑ := by dsimp [dₑ,tailWidth]; omega
  have hkd : k ≤ dₑ := by rw [H.early] at hKI; omega
  have hdb : dₑ ≤ b := by dsimp [dₑ,tailWidth]; omega
  have hOrder := H.anchors s dₑ hD
  have h₂ : familyTwo A P.T P.E C β f s = familyTwo A P.T P.E C β f' s :=
    familyTwo_congr H.modulus hSuf hEval hOrder hkd hdb le_rfl he
  by_cases hElig : P.S.eligible P.A f s
  · exact P.eligible_frame_read_of_windows S C β H hs hElig he
  · have hh : ¬ P.E.headFault f s := fun h => hElig (.inl h)
    have hCan := hw.candidate P.geometry he hNear
    have hElig' : ¬ P.S.eligible P.A f' s := fun h => hElig (h.imp hFault.mpr hCan.mpr)
    have hFault' := mt hFault.mpr hh
    have hContact := (hw.first he hNear).contact (P.S.C.placed_four P.S.move)
    have hcEq : P.contactOrigin f s = P.contactOrigin f' s := by
      unfold contactOrigin
      change P.S.contact P.A f' (s+0) = (P.S.contact P.A f s).map _ at hContact
      have hsEq : P.S.contact P.A f' s = P.S.contact P.A f s := by simpa using hContact
      rw [hsEq]
    cases hc : P.contactOrigin f s with
    | none => rw [frame_no_contact A P.T P.E C β hh hc,frame_no_contact A P.T P.E C β hFault' (hcEq.symm.trans hc)]; exact h₂
    | some t =>
      have hc' := hcEq.symm.trans hc
      have hUse := P.contact_use_of_skipped_ineligible hSkip hElig hc
      rw [frame_contact A P.T P.E C β hh hc hUse,
        frame_contact A P.T P.E C β hFault' hc' (P.contact_use_of_skipped_ineligible hSkip' hElig' hc')]
      obtain ⟨htHead,htNear,_⟩ := P.contactOrigin_spec hc
      have htEnd : (P.E.evaluate f t).ending = b := P.contactOrigin_end hh hc hUse
      have hGeo := P.common_geometry S htHead htNear hEarly hLong htEnd
      have htNear' : |t-s| ≤ 2*P.S.H := htNear.trans (by have := P.S.nonneg; omega)
      have hself : |t-t| ≤ 2*P.S.H := by simp; have := P.S.nonneg; omega
      have htVis := hw.visible t htNear'
      have hv := htVis.searches t hself 0 (by simpa using hw.span)
      rw [add_zero] at hv
      have htSelf : |t-t| ≤ P.S.H := by simpa using P.S.nonneg
      have htFault : P.E.headFault f t ↔ P.E.headFault f' t := by
        have h := (hw.first he htNear').eligibility t hself
        change P.E.headFault f t ↔ P.E.headFault f' (t+0) at h
        simpa only [add_zero] using h
      have htContact : P.E.contactBase f t = P.E.contactBase f' t := by
        apply P.S.contact_congr P.A htVis hw.span he
        intro x hx
        apply hw.local_read _ _ he
        rw [show x-s=(x-t)+(t-s) by ring]
        exact (abs_add_le ..).trans ((add_le_add hx htNear).trans (by have := P.S.nonneg; omega))
      have htEval := DeepEvalLocal.evaluate_congr_at_end H₀ ⟨hv,htVis.aux_left t htSelf,htVis.aux_right t htSelf⟩
        H.adjustment he htEnd.le htFault htContact
      have htη : P.E.η f t = P.E.η f' t := (P.E.searches.searches_congr hv he).1
      have htBase : t-3*P.E.scale.width-P.E.normalizationBound ≤ (P.E.evaluate f t).base := by
        rw [←P.headBase_at_fault htHead]
        exact (P.E.headBase_bounds H₀ f t).1
      have htGap := abs_le.mp (show |t-s| ≤ P.E.scale.width-P.E.normalizationBound by omega)
      have htK : k ≤ (P.E.evaluate f t).base+5*P.E.scale.width := by rw [H.early] at hKI; omega
      have htU : (P.E.evaluate f t).base+40*P.E.scale.width ≤ b := hGeo.2.1.trans htEnd.le
      have hρ := P.rho_read S C β H htHead htEnd htEval htK htU he
      have htTail := commonTail_congr htEval hρ (hkd.trans hGeo.2.2) htEnd.le he
      exact atContact_congr H.modulus hSuf htEval htη htU (H.anchors _ _ (hD.trans hGeo.2.2)) he htTail

theorem restart_frame_read (H : FrameWindows P S) {f f' : ℤ → α} {s k : ℤ}
    (hs : k-s ∈ P.S.positions) (hRestart : (P.E.evaluate f s).regular = false)
    (he : AgreesOn f f' k (P.E.evaluate f s).ending) :
    frame (S.plan P.T P.E) P.T P.E C β P.contactOrigin f s =
      frame (S.plan P.T P.E) P.T P.E C β P.contactOrigin f' s :=
  P.skipped_frame_read S C β H hs (Or.inl hRestart) he

variable [Nonempty α]

theorem restart_word_frame_read (H : FrameWindows P S)
    (hp : ∃ p ∈ P.S.positions, 0 ≤ p) (R : WordReads (S.plan P.T P.E) P.T P.E C β)
    {w : List α} (hw : w ∈ R.code.restart) {f : ℤ → α} (hf : Realizes w 0 f) :
    frame (S.plan P.T P.E) P.T P.E C β P.contactOrigin (Parameters.streamOf w) 0 =
      frame (S.plan P.T P.E) P.T P.E C β P.contactOrigin f 0 := by
  obtain ⟨k,hk,hk0⟩ := hp
  let f₀ := Parameters.streamOf w
  have hf₀ := Parameters.streamOf_realizes w
  obtain ⟨he,hR⟩ := R.actual w hw.1 f₀ hf₀
  have hr := hR.trans hw.2
  apply P.restart_frame_read S C β H (s := 0) (k := k) (by simpa using hk) hr
  rw [he]
  have h := hf₀.agrees hf List.prefix_rfl
  exact fun i hi hi' => h i (hk0.trans hi) (by simpa only [zero_add] using hi')


end StarHeight.EarlyPlan.Program
