module

public import StarHeight.ProgramPair
public import StarHeight.EarlyMatch
public import StarHeight.EpisodeEarlyTransport

@[expose] public section

namespace StarHeight.EarlyPlan.Program

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers RightRegular
open EpisodeOuter EpisodeTerminal EpisodeTerminal.Parameters EarlyState
open scoped Classical Computability

variable {α M W : Type*} [Monoid M] [Fintype M] [AddCommGroup W] {g K r d N l B : ℕ} [NeZero l]
  (P : Program α W M g K r d N) (S : Sources α l B)
  (C : ClockTests (Tag M l B) W) (β : (Fin l → Entry M) → V M)

noncomputable def contactOrigin (f : ℤ → α) (s : ℤ) : Option ℤ :=
  (P.S.contact P.A f s).map Prod.snd

theorem contactOrigin_spec {f : ℤ → α} {s h : ℤ} (hc : P.contactOrigin f s = some h) :
    P.E.headFault f h ∧ |h-s| ≤ P.S.H ∧ P.E.contactBase f s = some (P.E.headBase f h) := by
  obtain ⟨⟨k,t⟩,hkt,hth⟩ := Option.map_eq_some_iff.mp hc
  change t = h at hth
  subst t
  obtain ⟨hk,hh⟩ := selectedContact_some hkt
  have hg := P.S.diameter _ hk _ hh.passes.offset
  rw [show k-s-(k-h)=h-s by ring] at hg
  refine ⟨hh.passes.eligible,hg,?_⟩
  change (P.S.terminal P.A).contactBase f s = _
  rw [P.S.contact_value,hkt]
  rfl

theorem contactOrigin_translate (H : P.E.Covariant) (f : ℤ → α) (s a : ℤ) :
    P.contactOrigin (StreamShift.shift f a) (s+a) = (P.contactOrigin f s).map (·+a) := by
  have hLocal : ∀ t, P.A.localFault (StreamShift.shift f a) (t+a) ↔ P.A.localFault f t :=
    fun t => H.localFault f t a
  have hCompare := P.S.first_compare P.A (f := f) (f' := StreamShift.shift f a) (s := s) (a := a)
    (fun t _ => (P.A.head_shift_local f t a hLocal).symm)
    (fun i t j _ => (P.S.band i).read_translate P.S.H f t a j)
  unfold contactOrigin Scheme.contact
  rw [hCompare.contact (P.S.C.placed_four P.S.move)]
  cases selectedContact P.S.positions (P.S.first P.A f) s <;> rfl


theorem contactOrigin_end {f : ℤ → α} {s h : ℤ} (hh : ¬ P.E.headFault f s)
    (hc : P.contactOrigin f s = some h)
    (huse : (P.E.evaluate f s).regular = false ∨ MarkedException P.E f s h) :
    (P.E.evaluate f h).ending = (P.E.evaluate f s).ending := by
  obtain ⟨hHead,hnear,hBase⟩ := P.contactOrigin_spec hc
  have hW : (P.E.searches.B-1)*P.E.searches.S ≤ 2*P.E.searches.d := P.geometry.sweep
  have hGap : |h-s|+P.E.normalizationBound ≤ P.E.scale.width := by
    have hh₁ : P.S.H+P.E.normalizationBound ≤ P.E.scale.width := P.geometry.near
    omega
  have H : P.E.Bounds := P.geometry.bounds
  rcases huse with hrest | hMark
  · have hη := EarlyEnds.no_marker hW (Or.inl hrest) hh
    cases hm : P.E.η f h with
    | none =>
      apply (EarlyEnds.shared_unmarked H hrest hh hη hm hHead hBase _ hGap).symm
      rw [show P.E.center s-P.E.center h= -(h-s) by unfold center;ring,abs_neg]
      have h := P.geometry.overlap
      change (P.E.searches.d:ℤ)^2+P.S.H ≤ P.E.searches.K at h
      omega
    | some m =>
      obtain ⟨v,hv⟩ := P.E.seed_of_no_marker hη
      obtain ⟨ha,hb⟩ := Scheme.MatchBounds.space P.S P.A P.geometry (f := f) hnear hm
      have hnorm := (H.normalization v s).1
      have hπ : 0 < P.E.scale.width := H.width_pos
      change m+P.E.auxiliary+P.E.adjustLength ≤ s-P.E.normalizationBound+P.E.scale.restartLength-23*P.E.scale.width at hb
      change s-P.E.normalizationBound ≤ P.E.normalize v s at hnorm
      have hSpace : m+P.E.auxiliary+P.E.adjustLength ≤ P.E.normalize v s+P.E.scale.restartLength-20*P.E.scale.width := by omega
      exact (EarlyEnds.shared_marked H hrest hh hη hm hv hBase hGap ha hSpace).symm
  · obtain ⟨he,_,_,hm,q,hq,hgate⟩ := hMark
    cases hη : P.E.η f h with
    | none => contradiction
    | some m =>
      obtain ⟨ha,hb⟩ := Scheme.MatchBounds.space P.S P.A P.geometry (f := f) hnear hη
      obtain ⟨hs,ht,_⟩ := EarlyEnds.same_marked_exception H hW ⟨he,hh⟩ hη hq hgate hGap ha hb
      exact ht.trans hs.symm

theorem headBase_at_fault {f : ℤ → α} {h : ℤ} (hHead : P.E.headFault f h) :
    P.E.headBase f h = (P.E.evaluate f h).base := by
  cases hη : P.E.η f h with
  | some m => rw [P.E.evaluate_marked hη]; exact EarlyEnds.headBase_marked hη
  | none =>
    obtain ⟨v,hv,he⟩ := P.E.evaluate_unmarked hη
    simp only [headBase,hη,hv,he]
    unfold unmarked
    cases hq : P.E.nextMismatch f v (P.E.center h) (P.E.normalize v h) with
    | none => simp [hq,restart,hHead]
    | some q => cases he' : P.E.scale.unmarkedEnd (P.E.normalize v h) q <;> simp [hq,he',restart,hHead]

omit [NeZero l] in
theorem common_geometry {f : ℤ → α} {s h : ℤ} (hHead : P.E.headFault f h) (hNear : |h-s| ≤ P.S.H)
    (hEarly : S.earlyEnd ≤ P.E.scale.width) (hLong : 60*P.E.scale.width ≤ P.E.scale.restartLength)
    (hEnd : (P.E.evaluate f h).ending = (P.E.evaluate f s).ending) :
    s+(S.plan P.T P.E).earlyEnd ≤ (P.E.evaluate f h).base+40*P.E.scale.width ∧
    (P.E.evaluate f h).base+40*P.E.scale.width ≤ (P.E.evaluate f h).ending ∧
    (P.E.evaluate f s).ending-tailWidth P.E ≤ (P.E.evaluate f h).base+40*P.E.scale.width := by
  have hπ : 0 < P.E.scale.width := P.geometry.bounds.width_pos
  have hnear : P.S.H+P.E.normalizationBound ≤ P.E.scale.width := P.geometry.near
  have hU : 0 ≤ P.E.normalizationBound := P.geometry.bounds.bound_nonneg
  have hHeadBounds := P.E.headBase_bounds P.geometry.bounds f h
  rw [P.headBase_at_fault hHead] at hHeadBounds
  obtain ⟨hlo,hhi⟩ := P.E.length_bounds P.geometry.bounds f s
  obtain ⟨hlo',_⟩ := P.E.length_bounds P.geometry.bounds f h
  obtain ⟨hL,hR⟩ := abs_le.mp hNear
  change _ + S.earlyEnd ≤ _ ∧ _
  unfold tailWidth
  exact ⟨by omega,by omega,by omega⟩

variable [Nonempty α]

/-- The restart shift is the translation part of the frame on a realization
of its word. -/
noncomputable def restartShift (w : List α) : V M :=
  ((frame (S.plan P.T P.E) P.T P.E C β P.contactOrigin (Parameters.streamOf w) 0).apply 1 (0,1)).1

theorem restartShift_eq {w : List α} {f : ℤ → α} {s : ℤ} (H : P.E.Covariant)
    (hB : (0:ℤ) < B) (hSlope : 0 ≤ S.references.rightSlope)
    (hc : P.contactOrigin (StreamShift.shift f (-s)) 0 = (P.contactOrigin f s).map (· + -s))
    (hRead : ∀ f₀, Realizes w 0 f₀ →
      frame (S.plan P.T P.E) P.T P.E C β P.contactOrigin (Parameters.streamOf w) 0 =
      frame (S.plan P.T P.E) P.T P.E C β P.contactOrigin f₀ 0)
    (hf : Realizes w s f) : P.restartShift S C β w =
      ((frame (S.plan P.T P.E) P.T P.E C β P.contactOrigin f s).apply 1 (0,1)).1 := by
  let f₀ := StreamShift.shift f (-s)
  have hf₀ : Realizes w 0 f₀ := by simpa only [add_neg_cancel] using StreamShift.realizes hf (-s)
  have hh := frame_translate (T := P.T) (C := C) (β := β) H hB hSlope P.contactOrigin f s (-s)
  rw [add_neg_cancel] at hh
  unfold restartShift
  rw [hRead f₀ hf₀,hh hc]

omit [Nonempty α] in
set_option maxHeartbeats 900000 in
/-- The frame lift has the true physical linear product. Its translation on
regular episodes is the outer translation. -/
theorem frame_lift {f : ℤ → α} {s : ℤ} (hEarly : 0 ≤ S.earlyEnd ∧ S.earlyEnd ≤ P.E.scale.width)
    (hLong : 60*P.E.scale.width ≤ P.E.scale.restartLength)
    (hMarked : ∀ h, P.contactOrigin f s = some h → MarkedException P.E f s h →
      rho (S.plan P.T P.E) P.T P.E C β f h = 0 ∧
      C.offChoice (P.E.clock ((P.E.evaluate f s).anchor-(S.plan P.T P.E).referenceOrigin s)) = none ∧
      ∀ a, (S.plan P.T P.E).mainAnchors f s = some a → a (Fin.last l) ≤ (P.E.evaluate f s).ending-tailWidth P.E) :
    ∃ δ : V M,
      (∀ m x, (frame (S.plan P.T P.E) P.T P.E C β P.contactOrigin f s).apply
        (m*product P.T f s (s+S.earlyEnd)) x =
        OAI.GeneralizedStarHeight.Homogenization.lift (action M (m*product P.T f s (P.E.evaluate f s).ending)) δ x) ∧
      ((P.E.evaluate f s).regular = true → δ = sigma (S.plan P.T P.E) P.T P.E C β f s (P.E.evaluate f s).ending) := by
  let A := S.plan P.T P.E
  let E := P.E
  have hI : s ≤ s+A.earlyEnd := by change s ≤ s+S.earlyEnd; omega
  have hEnd : s+A.earlyEnd ≤ (E.evaluate f s).ending := by
    have hB := (E.length_bounds P.geometry.bounds f s).1
    have hπ : 0 < E.scale.width := P.geometry.bounds.width_pos
    change _ ≤ (E.evaluate f s).ending-s at hB
    change 60*E.scale.width ≤ E.scale.restartLength at hLong
    change 0 ≤ S.earlyEnd ∧ S.earlyEnd ≤ E.scale.width at hEarly
    change s+S.earlyEnd ≤ _
    omega
  have hOrd := familyTwo_apply_lift A P.T E C β f s
  by_cases hh : E.headFault f s
  · have hRange := P.common_geometry S hh (by simpa using P.S.nonneg) hEarly.2 hLong rfl
    rw [frame_familyOne A P.T E C β hh]
    refine ⟨sigma A P.T E C β f s (E.evaluate f s).ending,fun m x => ?_,fun _ => rfl⟩
    rw [familyOne_eq_familyTwo A P.T E C β f s _ _ hRange.1 hRange.2.1 (fun _ => hRange.2.2)]
    exact hOrd m x hI hEnd
  · cases hC : P.contactOrigin f s with
    | none =>
      rw [frame_no_contact A P.T E C β hh hC]
      exact ⟨_,fun m x => hOrd m x hI hEnd,fun _ => rfl⟩
    | some h =>
      by_cases hm : MarkedException E f s h
      · have he := P.contactOrigin_end hh hC (Or.inr hm)
        obtain ⟨hHead,hNear,_⟩ := P.contactOrigin_spec hC
        obtain ⟨h₀,h₁,h₂⟩ := P.common_geometry S hHead hNear hEarly.2 hLong he
        have hr := hm.1.1
        obtain ⟨hρ,hGood,ha⟩ := hMarked h hC hm
        rw [frame_contact A P.T E C β hh hC (Or.inr hm)]
        refine ⟨_,fun m x => ?_,fun _ => rfl⟩
        rw [atContact_eq_regular A P.T E C β f s h _ _ hm.2.2.2.1 hr he hρ hGood h₀ h₁ h₂ ha]
        exact hOrd m x hI hEnd
      · cases hr : (E.evaluate f s).regular with
        | false =>
          have he := P.contactOrigin_end hh hC (Or.inl hr)
          obtain ⟨hHead,hNear,_⟩ := P.contactOrigin_spec hC
          obtain ⟨h₀,h₁,_⟩ := P.common_geometry S hHead hNear hEarly.2 hLong he
          rw [frame_contact A P.T E C β hh hC (Or.inl hr)]
          refine ⟨contactCorrection A P.T E C β f s h,fun m x => ?_,by simp⟩
          have h := contact_apply_lift A P.T E C β f s h m x hI h₀ h₁
          rw [he] at h
          exact h
        | true =>
          rw [familyTwo_no_contact A P.T E C β hh (fun h' hh' => by
            obtain rfl := Option.some.inj (hC.symm.trans hh')
            exact fun hy => hy.elim (by simp [hr]) hm)]
          exact ⟨_,fun m x => hOrd m x hI hEnd,fun _ => rfl⟩

set_option maxHeartbeats 1000000 in
/-- Match the effective early-product formula to the actual one-episode
update used by the program. -/
theorem frame_eq_act (R : WordReads (S.plan P.T P.E) P.T P.E C β)
    (hCov : P.E.Covariant) (hB : (0:ℤ)<B) (hSlope : 0 ≤ S.references.rightSlope)
    (hFrames : P.F = frame (S.plan P.T P.E) P.T P.E C β P.contactOrigin)
    (hShift : P.shift = R.shift (P.restartShift S C β)) (hI : P.I = S.earlyEnd)
    (hEarly : 0 ≤ S.earlyEnd ∧ S.earlyEnd ≤ P.E.scale.width)
    (hLong : 60*P.E.scale.width ≤ P.E.scale.restartLength)
    {f : ℤ → α} {s : ℤ}
    (hEpisode : piece f s (P.run.next f s) ∈ R.code.episodes)
    (hMarked : ∀ h, P.contactOrigin f s = some h → MarkedException P.E f s h →
      rho (S.plan P.T P.E) P.T P.E C β f h = 0 ∧
      C.offChoice (P.E.clock ((P.E.evaluate f s).anchor-(S.plan P.T P.E).referenceOrigin s)) = none ∧
      ∀ a, (S.plan P.T P.E).mainAnchors f s = some a → a (Fin.last l) ≤ (P.E.evaluate f s).ending-tailWidth P.E)
    (hRead : (P.E.evaluate f s).regular = false → ∀ f₀, Realizes (piece f s (P.run.next f s)) 0 f₀ →
      frame (S.plan P.T P.E) P.T P.E C β P.contactOrigin (Parameters.streamOf (piece f s (P.run.next f s))) 0 =
      frame (S.plan P.T P.E) P.T P.E C β P.contactOrigin f₀ 0) (m : M) (x : Space M) :
    (P.F f s).apply (m*product P.T f s (s+P.I)) x = P.act (piece f s (P.run.next f s)) (L m x) := by
  let b := (P.E.evaluate f s).ending
  let w := piece f s b
  have he : P.run.next f s = b := rfl
  have hw : w ∈ R.code.episodes := hEpisode
  have hf : Realizes w s f := by
    rw [realizes_iff_segment]
    simp [w,piece,length_segment]
  obtain ⟨δ,hFrame,hRegular⟩ := P.frame_lift S C β hEarly hLong hMarked
  have hKind := (R.actual_at hCov hw hf).2
  have hδ : P.shift w = δ := by
    rw [hShift]
    cases hReg : (P.E.evaluate f s).regular with
    | true =>
      have hw' : w ∈ R.code.regular := ⟨hw,hKind.symm.trans hReg⟩
      exact (R.shift_eq_at hCov hB hSlope _ hw' hf).trans (hRegular hReg).symm
    | false =>
      have hn : w ∉ R.code.regular := fun h => Bool.noConfusion (hReg.symm.trans (hKind.trans h.2))
      rw [WordReads.shift,dite_eq_right hn]
      have hContact := P.contactOrigin_translate hCov f s (-s)
      rw [add_neg_cancel] at hContact
      rw [show w = piece f s (P.run.next f s) from rfl,
        P.restartShift_eq S C β hCov hB hSlope hContact (hRead hReg) hf]
      rw [frame_zero_input _ _ _ _ _ _ _ _ 1 (1*product P.T f s (s+S.earlyEnd))]
      have hh := congrArg Prod.fst (hFrame 1 (0,1))
      simpa [OAI.GeneralizedStarHeight.Homogenization.lift] using hh
  rw [hFrames,hI,hFrame]
  change _ = OAI.GeneralizedStarHeight.Homogenization.lift
    (action M (product P.T f s b)) (P.shift w) (L m x)
  simp [hδ,b,OAI.GeneralizedStarHeight.Homogenization.lift,action_mul]


omit [Nonempty α] in
theorem plainLaw_of_frameLaw {f : ℤ → α} {s : ℤ}
    (hFrames : P.F = frame (S.plan P.T P.E) P.T P.E C β P.contactOrigin) (h : P.FrameLaw f s) :
    P.PlainLaw f s := by
  intro hRestart hHead hContact
  have hc : P.contactOrigin f s = none := by simp [contactOrigin,hContact]
  have he := congrArg Prod.fst (h 1 (0,1))
  rw [hFrames,frame_no_contact _ _ _ _ _ hHead hc,familyTwo_restart _ _ _ _ _ hRestart] at he
  simpa [act,OAI.GeneralizedStarHeight.Homogenization.lift] using he.symm


end StarHeight.EarlyPlan.Program
