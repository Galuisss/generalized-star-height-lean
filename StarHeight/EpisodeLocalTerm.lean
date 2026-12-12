module

public import StarHeight.EpisodeEarlyRead
public import StarHeight.ParamsSendRecord

@[expose] public section

namespace StarHeight.EarlyPlan.Scheme

open EpisodeCompetition EpisodeTerminal

variable {α M W : Type*} [Fintype M] [AddCommGroup W] {g K r : ℕ}
  {S : Scheme α M g K r} {A : Parameters α W}
  {f f' : ℤ → α} {s a : ℤ} {mid mid' : ℤ → Prop}

theorem target_transfer (hs : ¬S.eligible A f s) (hs' : ¬S.eligible A f' (s+a))
    (hc : S.contact A f' (s+a) = (S.contact A f s).map (fun z => (z.1+a,z.2+a)))
    (hp : ∀ k t, S.potential A f mid s k t ↔ S.potential A f' mid' (s+a) (k+a) (t+a)) :
    S.target A f' mid' (s+a) = (S.target A f mid s).map (fun z => (z.1+a,z.2+a)) := by
  cases h : S.contact A f s with
  | some p => simp only [target,h,hc,Option.map_some]
  | none =>
    by_cases he : ∃ k t, S.potential A f mid s k t
    · obtain ⟨k,t,he⟩ := he
      rw [S.target_eq A f' mid' hs' ((hp k t).mp he),S.target_eq A f mid hs he]
      rfl
    · have he' : ¬ ∃ p : ℤ × ℤ, S.potential A f' mid' (s+a) p.1 p.2 := by
        rintro ⟨⟨k,t⟩,hkt⟩
        apply he
        refine ⟨k-a,t-a,(hp _ _).mpr ?_⟩
        simpa only [sub_add_cancel] using hkt
      simp only [target,h,hc,Option.map_none,dite_eq_right he']
      rw [dite_eq_right (fun ⟨p,hh⟩ => he ⟨p.1,p.2,hh⟩),Option.map_none]

end StarHeight.EarlyPlan.Scheme

namespace StarHeight.EarlyPlan.Program

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers RightRegular
open EpisodeOuter EarlyState EpisodeTerminal EpisodeCompetition EpisodeTuple DeepStop
open scoped Classical

variable {α M W : Type*} [Monoid M] [Fintype M] [AddCommGroup W]
  {g K r d N : ℕ} (P : Program α W M g K r d N)

theorem origin_le_cut {s k : ℤ} (hk : k-s ∈ P.S.positions) : s ≤ k ∧ k ≤ s+P.I := by
  obtain ⟨i,hi⟩ := Set.mem_toFinset.mp hk
  have hpos := P.layout.interior i
  have h₀ := P.layout.sorted (Fin.zero_le (P.layout.index i).castSucc)
  have h₁ := P.layout.sorted (Fin.le_last (P.layout.index i).succ)
  rw [P.layout.start] at h₀
  change P.S.position i = k-s at hi
  rw [←P.placed] at hi
  unfold I
  have hGap : 0 ≤ 2*(d:ℤ)^2+2*(Fintype.card M:ℤ)*d := by positivity
  exact ⟨by have := hpos.1; omega,by have := hpos.2; omega⟩

theorem localTerm_translate {allow : (ℤ → α) → ℤ → ℤ → Prop} (H : P.ReadLaw allow)
    (f : ℤ → α) (s a : ℤ) (m : Memory M g K r) :
    P.localTerm (StreamShift.shift f a) (s+a) m = P.localTerm f s m := by
  let f' := StreamShift.shift f a
  have hE := H.covariant
  have hc := Scheme.contact_shift hE f s a
  have hC := Scheme.chart_shift hE f s a
  have hHead : P.A.headFault f' (s+a) ↔ P.A.headFault f s := P.E.headFault_translate hE f s a
  have hCandidate := hC.second_match s (show |s-s| ≤ 2*P.S.H by
    simp only [sub_self,abs_zero]; have := P.S.nonneg; omega)
  have hEl : P.S.eligible P.A f' (s+a) ↔ P.S.eligible P.A f s :=
    or_congr hHead hCandidate.symm
  have hP (k t : ℤ) :
      P.S.potential P.A f (P.middle f) s k t ↔ P.S.potential P.A f' (P.middle f') (s+a) (k+a) (t+a) := by
    unfold Scheme.potential
    rw [add_sub_add_right_eq_sub,P.middle_shift hE]
    exact and_congr_right fun hk => and_congr_left' (hC.accepts hk)
  unfold localTerm Scheme.correction
  rw [P.tuple_translate f s a m,hEl,P.middle_shift hE,H.frame_shift]
  split_ifs with hs
  · rfl
  · rfl
  · rw [Scheme.target_transfer hs (fun h => hs (hEl.mp h)) hc hP]
    cases h : P.S.target P.A f (P.middle f) s with
    | none => rfl
    | some p =>
      obtain ⟨k,t⟩ := p
      simp only [Option.map_some,add_sub_add_right_eq_sub,H.frame_shift]

variable {j B : ℕ} [NeZero j] (S : Sources α j B)
  (C : ClockTests (Tag M j B) W) (β : (Fin j → Entry M) → V M)

private theorem option_map_identity {X : Type*} (x : Option X) : x.map (fun z => z) = x := by
  cases x <;> rfl

set_option maxHeartbeats 1500000 in
/-- All products and both contests of a skipped local term can be read
inside its own episode, including a selected contact or secondary origin. -/
theorem localTerm_congr_skipped (H : P.FrameWindows S)
    (hFrames : P.F = frame (S.plan P.T P.E) P.T P.E C β P.contactOrigin)
    (hSlot : P.S.positions.Nonempty) {f f' : ℤ → α} {s : ℤ}
    (hs : SkippedAt P.E f s) (he : AgreesOn f f' s (P.E.evaluate f s).ending)
    (m : Memory M g K r) : P.localTerm f s m = P.localTerm f' s m := by
  let b := (P.E.evaluate f s).ending
  obtain ⟨p,hp⟩ := hSlot
  have hp₁ : s+p-s ∈ P.S.positions := by simpa only [add_sub_cancel_left] using hp
  have h₀ (k : ℤ) (hk : k-s ∈ P.S.positions) : AgreesOn f f' k b :=
    fun i hi hi' => he i ((P.origin_le_cut hk).1.trans hi) hi'
  have hw := H.contest f s (s+p) hp₁
  have hNear : |s-s| ≤ 2*P.S.H := by simp; have := P.S.nonneg; omega
  have ⟨_,hMiddle⟩ := P.window_read hw (h₀ _ hp₁) rfl (P.origin_le_cut hp₁).2
  have hEl : P.S.eligible P.A f s ↔ P.S.eligible P.A f' s := by
    have hh := (hw.first (h₀ _ hp₁) hNear).eligibility s hNear
    change P.A.headFault f s ↔ P.A.headFault f' (s+0) at hh
    rw [add_zero] at hh
    exact or_congr hh (hw.candidate P.geometry (h₀ _ hp₁) hNear)
  have hContact : P.S.contact P.A f' s = P.S.contact P.A f s := by
    have hh := (hw.first (h₀ _ hp₁) hNear).contact (P.S.C.placed_four P.S.move)
    change P.S.contact P.A f' (s+0) = (P.S.contact P.A f s).map _ at hh
    simpa only [add_zero,Prod.mk.eta,option_map_identity] using hh
  have hSource : P.F f s = P.F f' s := by
    rw [hFrames]
    exact P.skipped_frame_read S C β H hp₁ hs (h₀ _ hp₁)
  have hI : s+P.I ≤ b := by
    have hO := (H.outer_from_cut f s (s+p) hp₁).early.2
    change s+S.earlyEnd+P.E.adjustLength ≤ b at hO
    rw [H.early]
    omega
  have hTuple := P.tuple_congr m hI he
  have hAccept (k t : ℤ) (hk : k-s ∈ P.S.positions) : P.S.accepts P.A f k t ↔ P.S.accepts P.A f' k t := by
    have hh := ((H.contest f s k hk).chart P.geometry (h₀ k hk)).accepts (t := t) hk
    simpa only [add_zero] using hh
  have hTargetWindow (k t : ℤ) (hk : k-s ∈ P.S.positions) (ha : P.S.accepts P.A f k t) :
      (P.middle f t ↔ P.middle f' t) ∧ P.F f t = P.F f' t := by
    have hEnd : (P.E.evaluate f t).ending = b := (P.S.same_end P.A P.geometry hs hk ha).symm
    have hkt := P.S.accepts_offset P.A f ha
    have hw' := H.contest f t k hkt
    have hAgree : AgreesOn f f' k (P.E.evaluate f t).ending := by
      rw [hEnd]
      exact h₀ k hk
    have htm := (P.window_read hw' hAgree rfl (P.origin_le_cut hkt).2).2
    exact ⟨htm,P.frame_read_of_windows S C β H hFrames hkt ha hAgree⟩
  have hP (k t : ℤ) :
      P.S.potential P.A f (P.middle f) s k t ↔ P.S.potential P.A f' (P.middle f') (s+0) (k+0) (t+0) := by
    simp only [add_zero,Scheme.potential]
    constructor
    · rintro ⟨hk,ha,hm⟩
      exact ⟨hk,(hAccept k t hk).mp ha,mt (hTargetWindow k t hk ha).1.mpr hm⟩
    · rintro ⟨hk,ha,hm⟩
      have ha' := (hAccept k t hk).mpr ha
      exact ⟨hk,ha',mt (hTargetWindow k t hk ha').1.mp hm⟩
  unfold localTerm Scheme.correction
  rw [hTuple,←hEl,←hMiddle,hSource]
  split_ifs with hEligible
  · rfl
  · rfl
  · have hC : P.S.contact P.A f' (s+0) = (P.S.contact P.A f s).map (fun z => (z.1+0,z.2+0)) := by
      simpa only [add_zero,Prod.mk.eta,option_map_identity] using hContact
    have hE' : ¬P.S.eligible P.A f' (s+0) := by simpa only [add_zero] using mt hEl.mpr hEligible
    have hTarget := Scheme.target_transfer hEligible hE' hC hP
    simp only [add_zero,Prod.mk.eta,option_map_identity] at hTarget
    rw [hTarget]
    cases ht : P.S.target P.A f (P.middle f) s with
    | none => rfl
    | some z =>
      obtain ⟨k,t⟩ := z
      have hF : P.F f t = P.F f' t := by
        cases hc : P.S.contact P.A f s with
        | none =>
          simp only [Scheme.target,hc] at ht
          split at ht
          · rename_i ex
            have hkt := ex.choose_spec
            rw [Option.some.inj ht] at hkt
            exact (hTargetWindow k t hkt.1 hkt.2.1).2
          · contradiction
        | some p =>
          have hz : p = (k,t) := by simpa only [Scheme.target,hc,Option.some.injEq] using ht
          subst p
          obtain ⟨hk,ha⟩ := selectedContact_some hc
          have hCt : P.contactOrigin f s = some t := by simp only [contactOrigin,hc,Option.map_some]
          have hh : ¬ P.E.headFault f s := fun h => hEligible (.inl h)
          have hUse := P.contact_use_of_skipped_ineligible hs hEligible hCt
          have hEnd := P.contactOrigin_end hh hCt hUse
          rw [hFrames]
          exact P.eligible_frame_read_of_windows S C β H ha.passes.offset (.inl ha.passes.eligible)
            (by rw [hEnd]; exact h₀ k hk)
      simp only [hF]

end StarHeight.EarlyPlan.Program
