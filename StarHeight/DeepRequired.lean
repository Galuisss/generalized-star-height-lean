module

public import StarHeight.DeepPhysicalCoverage
public import StarHeight.EpisodeEarlyProgram
public import StarHeight.Joint

@[expose] public section

namespace StarHeight.DeepPhysical

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint
open DeepHead DeepStop DeepTracking DeepActual DeepKeep DeepCross EpisodeDeep
open scoped Classical

variable {α V : Type*} [AddCommGroup V]
variable {A : Parameters α V} {f v : ℤ → α} {s q : ℤ}
variable {offset I : ℤ} {Δ : Set ℤ} {legal : (ℤ → α) → ℤ → Prop}
variable {contact : Option ℤ} {middle : Bool}

theorem restart_threshold (B : A.Bounds)
    (hNo : A.η f s = none) (hSeed : A.seed f (A.center s) = some v)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q)
    (hRestart : (A.evaluate f s).regular = false) :
    A.scale.upper ((q - A.normalize v s) % A.scale.modulus) ≤ q - A.normalize v s := by
  by_contra! h
  have hπ := B.width_pos A
  have hUpper := upper_lt B (q - A.normalize v s)
  have hq' : q < A.normalize v s + A.scale.stop := by unfold Scale.stop; omega
  have hMismatch : A.nextMismatch f v (A.center s) (A.normalize v s) = some q := by
    rw [nextMismatch,first_mismatch_from_disagreement hq,ite_eq_left hq']
  obtain ⟨b, hb⟩ : ∃ b, A.scale.unmarkedEnd (A.normalize v s) q = some b := by
    simp only [Scale.unmarkedEnd]
    split_ifs <;> exact ⟨_, rfl⟩
  have hreg : (A.evaluate f s).regular = true := by
    simp only [evaluate,hNo,hSeed,unmarked,hMismatch,hb]
  rw [hreg] at hRestart
  cases hRestart

theorem initial_tail_of_restart (B : A.Bounds)
    (S : Sender A f v legal Δ I s offset contact middle)
    (hNear : ∀ h, contact = some h → |h-s| + A.normalizationBound ≤ A.scale.width)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q)
    (hRestart : (A.evaluate f s).regular = false)
    (F : Fields) (hRow : F.row = (data A f v s contact).row)
    (hShift : F.row ≠ .marked → F.normalizedShift = (data A f v s contact).base - A.normalize v s) :
    TailTest A.scale F (q - (data A f v s contact).base) := by
  have hTh := restart_threshold B S.no_marker S.seed hq hRestart
  by_cases hm : F.row = .marked
  · simp only [TailTest,hm]
    cases hc : contact with
    | none =>
      rw [hc, data_plain] at hRow
      rw [hm] at hRow
      cases hRow
    | some h =>
      have hNear' := hNear h hc
      cases hη : A.η f h with
      | none =>
        rw [hc, data_unmarked A hη, hm] at hRow
        cases hRow
      | some m =>
        rw [data_marked A hη]
        dsimp only
        have hLo := (B.normalization v s).1
        have hUp := (marked_base_bounds A B (f := f) (h := h) (m := m)).2
        have hMin := (upper_ge_minimum B _).trans hTh
        have hN' := (abs_le.mp (show |h-s| ≤ A.scale.width - A.normalizationBound by omega)).2
        omega
  · have he := hShift hm
    have hr : q - (data A f v s contact).base + F.normalizedShift = q - A.normalize v s := by omega
    cases h : F.row with
    | plain | unmarked => simpa only [TailTest,h,hr] using hTh
    | marked => exact (hm h).elim

/-- An initial failing tail test can only require the extra middle stop. -/
theorem initial_middle_if_needed (B : A.Bounds)
    (S : Sender A f v legal Δ I s offset contact middle)
    (hNear : ∀ h, contact = some h → |h-s| + A.normalizationBound ≤ A.scale.width)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q)
    (F : Fields) (hRow : F.row = (data A f v s contact).row)
    (hShift : F.row ≠ .marked → F.normalizedShift = (data A f v s contact).base - A.normalize v s)
    (hChoice : (A.evaluate f s).regular = false ∨
      (F.row = .marked ∧ A.scale.restartLength - 19 * A.scale.width ≤ q - (data A f v s contact).base) ∨
      (F.middle = true ∧ middle = true ∧
        65 * A.scale.restartLength ≤ 100 * (q - A.normalize v s) ∧
        (A.evaluate f s).regular = true))
    (hFail : ¬ TailTest A.scale F (q - (data A f v s contact).base)) :
    F.middle = true ∧ 65 * A.scale.restartLength ≤ 100 * (q - (data A f v s contact).base) ∧
      q - (data A f v s contact).base < A.scale.upper ((q - (data A f v s contact).base) % A.scale.modulus) ∧
      ∃ b, A.scale.unmarkedEnd (data A f v s contact).base q = some b := by
  rcases hChoice with hr | ⟨hMark,hLate⟩ | ⟨hm,hm',hRange,hReg⟩
  · exact (hFail (initial_tail_of_restart B S hNear hq hr F hRow hShift)).elim
  · exact (hFail (by simpa only [TailTest,hMark] using hLate)).elim
  · obtain ⟨hCont,_,_⟩ := S.middle_tests hm'
    obtain ⟨q',b,hq',hEnd,_,_,_⟩ := unmarked_regular_data S.no_marker S.seed hReg
    have he := MarkerSearch.firstAfter_unique hq (mismatch_found hq').1
    subst q'
    have hU : q - A.normalize v s < A.scale.upper ((q - A.normalize v s) % A.scale.modulus) := by
      simp only [Scale.unmarkedEnd] at hEnd
      split at hEnd
      · have h₁ := lower_lt_two_before_upper B (q - A.normalize v s)
        have h₂ := upper_ge_minimum B (q - A.normalize v s)
        have hp := B.width_pos A
        omega
      · split at hEnd
        · assumption
        · cases hEnd
    simpa only [hCont, data_plain] using And.intro hm ⟨hRange,hU,b,hEnd⟩


theorem sender_base_offset_bounds (B : A.Bounds)
    (_S : Sender A f v legal Δ I s offset contact middle)
    (hNear : ∀ h, contact = some h → |h-s| + A.normalizationBound ≤ A.scale.width) :
    (data A f v s contact).base - A.normalize v s ≤ A.scale.width ∧
      ((data A f v s contact).row = .marked →
        A.normalize v s - 4*A.scale.width ≤ (data A f v s contact).base) := by
  have hπ := B.width_pos A
  have hs := B.normalization v s
  cases hc : contact with
  | none =>
    rw [data_plain]
    dsimp only
    exact ⟨by omega, by simp⟩
  | some h =>
    have hN := hNear h hc
    have hA := abs_le.mp (show |h-s| ≤ A.scale.width - A.normalizationBound by omega)
    cases hη : A.η f h with
    | none =>
      rw [data_unmarked A hη]
      dsimp only
      have hh := B.normalization v h
      exact ⟨by omega, by simp⟩
    | some m =>
      rw [data_marked A hη]
      dsimp only
      have hB := marked_base_bounds A B (f := f) (h := h) (m := m)
      exact ⟨by omega, fun _ => by omega⟩

theorem sender_base_rough_variation (B : A.Bounds)
    (S : Sender A f v legal Δ I s offset contact middle)
    {H M : ℤ} (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hNear : ∀ h, contact = some h → |h - s| ≤ H)
    (hMarker : ∀ h m, contact = some h → A.η f h = some m → |m - h| ≤ M)
    (hEll : A.scale.stride ∣ A.scale.width) :
    CloseMod A.scale.stride (H+M+A.normalizationBound)
      ((data A f v s contact).base - A.normalize v s) := by
  have hU := B.bound_nonneg
  have hs := B.normalization v s
  cases hc : contact with
  | none =>
    rw [data_plain,sub_self]
    exact ⟨0, by simp only [zero_mul,sub_zero,abs_zero]; omega⟩
  | some h =>
    have hH' := abs_le.mp (hNear h hc)
    cases hη : A.η f h with
    | none =>
      rw [data_unmarked A hη]
      dsimp only
      have hh := B.normalization v h
      exact ⟨0, by simp only [zero_mul, sub_zero]; exact abs_le.mpr ⟨by omega,by omega⟩⟩
    | some m =>
      rw [data_marked A hη]
      have hv := S.auxiliary_agrees h m hc hη
      let a := A.normalize v (A.scale.markedBase h m) - A.scale.markedBase h m
      let b := A.normalize v s - s
      let u := (m-h) % A.scale.modulus
      have hf := (marked_base_rounding A (h := h) hv).of_dvd hEll
      change (A.marked f h m).base - h ≡ m-h-u*A.scale.stride+a [ZMOD A.scale.stride] at hf
      have hMod : (A.marked f h m).base - A.normalize v s ≡ m-s+a-b [ZMOD A.scale.stride] := by
        have he := (hf.add (Int.ModEq.refl (h-s-b))).add
          (Int.modEq_zero_iff_dvd.mpr (show A.scale.stride ∣ u*A.scale.stride from dvd_mul_left _ _)).symm
        convert he using 1 <;> dsimp only [b] <;> ring
      apply (CloseMod.congr hMod).mpr
      have ha := B.normalization v (A.scale.markedBase h m)
      have hm := abs_le.mp (hMarker h m hc hη)
      refine ⟨0, ?_⟩
      simp only [zero_mul,sub_zero]
      dsimp only [a,b]
      exact abs_le.mpr ⟨by omega,by omega⟩

end StarHeight.DeepPhysical

namespace StarHeight.EarlyPlan.Program

open OAI.GeneralizedStarHeight LocalMarkers EarlyEnds EarlyState
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeOuter
open DeepHead DeepStop DeepTracking

variable {α W M : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N : ℕ}
  (P : Program α W M g K r d N) {f v : ℤ → α} {s e : ℤ}

/-- The origins that require a deep cut, as opposed to merely admitting
a candidate deep sending prefix. -/
inductive NeedsDeep (f : ℤ → α) (s : ℤ) : Prop where
  | restart : (P.E.evaluate f s).regular = false → ¬ P.E.headFault f s → NeedsDeep f s
  | marked : ∀ h, P.contactOrigin f s = some h → MarkedException P.E f s h → NeedsDeep f s
  | middle : P.middle f s → NeedsDeep f s

theorem needsDeep_of_noEarly (hs : SkippedAt P.E f s) (hn : ¬ P.CanFinish f s) :
    P.NeedsDeep f s := by
  by_cases hm : P.middle f s
  · exact .middle hm
  have hHead : ¬ P.E.headFault f s := by
    intro hh
    exact hn ⟨.inl hh,hm⟩
  rcases hs with hRestart | hExc
  · exact .restart hRestart hHead
  have hDeleted : P.S.deleted P.A f s := by
    by_contra h
    exact hn ⟨.inr ⟨⟨hExc,hHead⟩,h⟩,hm⟩
  obtain ⟨k,t,m,q,hContact,hMarker,hq,hGate⟩ := hDeleted
  have hNo : P.E.η f s = none := EarlyEnds.no_marker P.geometry.sweep (.inr hExc) hHead
  refine .marked t ?_ ⟨hExc,hHead,hNo,?_,q,hq,hGate⟩
  · rw [contactOrigin,hContact]
    rfl
  · intro he
    have hMark : P.E.η f t = some m := hMarker
    rw [he] at hMark
    cases hMark

theorem needsDeep_on_cover {x : Space M} {promise : ℤ → List α → Prop}
    {j : EarlyPlan.Join α M g K r} (hs : SkippedAt P.E f s)
    (hr : P.ready f e x promise s j) (hn : ¬ P.useEarly f s j)
    (hCover : (P.run.record f s ≠ none ∨ j.2 ≠ []) → ¬ P.CanFinish f s) :
    P.NeedsDeep f s := by
  apply P.needsDeep_of_noEarly hs
  intro hh
  by_cases hNone : P.run.record f s = none
  · by_cases hEmpty : j.2 = []
    · exact hn ⟨⟨hr.2.1.trans hNone,hEmpty⟩,hh⟩
    · exact hCover (.inr hEmpty) hh
  · exact hCover (.inl hNone) hh

theorem sender_of_actual_head {offset : ℤ} {legal : (ℤ → α) → ℤ → Prop} {middle : Bool}
    (hHead : ¬ P.E.headFault f s) (hNo : P.E.η f s = none)
    (hSeed : P.E.seed f (P.E.center s) = some v)
    (hAux : ∀ t m, P.contactOrigin f s = some t → P.E.η f t = some m →
      P.E.adjustmentSeed f (m+P.E.auxiliary) = some v)
    (hContinue : AgreesOn f v (P.E.center s) ((data P.E f v s (P.contactOrigin f s)).base + offset))
    (hLegal : legal v ((data P.E f v s (P.contactOrigin f s)).base + offset))
    (hMid : middle = true → P.contactOrigin f s = none ∧ Near P.E v P.Δ s ∧
      AgreesOn f v (s+P.I) ((data P.E f v s (P.contactOrigin f s)).base + offset)) :
    Sender P.E f v legal P.Δ P.I s offset (P.contactOrigin f s) middle := by
  refine ⟨hNo,hHead,hSeed,?_,?_,hAux,hContinue,hLegal,hMid⟩
  · cases hc : P.contactOrigin f s with
    | none =>
      have he : P.S.contact P.A f s = none := by
        unfold contactOrigin at hc
        cases hh : P.S.contact P.A f s with
        | none => rfl
        | some a => rw [hh,Option.map_some] at hc; cases hc
      change (P.S.terminal P.A).contactBase f s = _
      rw [P.S.contact_value,he]
      rfl
    | some t =>
      obtain ⟨_,hNear,hB⟩ := P.contactOrigin_spec hc
      rw [hB]
      cases hm : P.E.η f t with
      | none =>
        obtain ⟨u,hu⟩ := P.E.seed_of_no_marker hm
        have hEq := P.E.overlap_seeds hSeed hu (P.overlap hNear)
        subst u
        simp only [DeepHead.contactBase,Option.map_some,data_unmarked P.E hm,
          headBase,hm,hu,Option.elim_some]
      | some m =>
        rw [EarlyEnds.headBase_marked hm]
        simp only [DeepHead.contactBase,Option.map_some,data_marked P.E hm]
  · intro h hh
    obtain ⟨⟨k,t⟩,hkt,hth⟩ := Option.map_eq_some_iff.mp hh
    change t=h at hth
    subst t
    obtain ⟨hk,ht⟩ := selectedContact_some hkt
    exact ⟨k-s,hk,k-h,ht.passes.offset,by ring⟩


theorem restart_auxiliary {q : Option ℤ}
    (hWhole : P.run.Reach f e) (hs : P.run.Reach f s) (hse : s < e)
    (hNo : P.E.η f s = none) (hSeed : P.E.seed f (P.E.center s) = some v)
    (hRestart : (P.E.evaluate f s).regular = false)
    (hq : mismatch f v (P.E.center s) e = q) :
    ∀ t m, P.contactOrigin f s = some t → P.E.η f t = some m →
      P.E.adjustmentSeed f (m+P.E.auxiliary) = some v := by
  intro t m hC hMarker
  have H : P.E.Bounds := P.geometry.bounds
  obtain ⟨_, hNear, _⟩ := P.contactOrigin_spec hC
  obtain ⟨hL, hR⟩ := Scheme.MatchBounds.space P.S P.A P.geometry (f := f) hNear hMarker
  have hπ := H.width_pos P.E
  have hU := H.bound_nonneg
  have hV := H.normalization v s
  change P.E.center s ≤ m + P.E.auxiliary at hL
  change m+P.E.auxiliary+P.E.adjustLength ≤
    s-P.E.normalizationBound+P.E.scale.restartLength-23*P.E.scale.width at hR
  apply (P.E.adjustmentSeed_spec).mpr
  refine ⟨(P.E.seed_spec.mp hSeed).1, ?_⟩
  cases q with
  | none =>
    have hEnd := (P.E.length_bounds H f s).1
    have he := Boundaries.next_fits H P.long hWhole hs hse
    exact fun x hx hx' => DeepCross.first_mismatch_before hq x (hL.trans hx) (by omega)
  | some q =>
    have hF := (mismatch_found hq).1
    have hBand := (DeepActual.upper_ge_minimum H _).trans
      (DeepPhysical.restart_threshold H hNo hSeed hF hRestart)
    exact fun x hx hx' => DeepCross.agrees_before_first hF x (hL.trans hx) (by omega)

theorem marked_auxiliary {t : ℤ} (hC : P.contactOrigin f s = some t)
    (hExc : MarkedException P.E f s t) :
    ∃ v, P.E.seed f (P.E.center s) = some v ∧
      ∀ h m, P.contactOrigin f s = some h → P.E.η f h = some m →
        P.E.adjustmentSeed f (m+P.E.auxiliary) = some v := by
  obtain ⟨hE,hGood,hNo,hMarked,q,hq,hGate⟩ := hExc
  obtain ⟨m,hm⟩ := Option.ne_none_iff_exists'.mp hMarked
  obtain ⟨_,hNear,_⟩ := P.contactOrigin_spec hC
  have H : P.E.Bounds := P.geometry.bounds
  have hGap : |t-s|+P.E.normalizationBound ≤ P.E.scale.width := by
    have h := P.geometry.near
    change P.S.H + P.E.normalizationBound ≤ P.E.scale.width at h
    omega
  obtain ⟨hL,hR⟩ := Scheme.MatchBounds.space P.S P.A P.geometry (f := f) hNear hm
  obtain ⟨_,_,v,hv,hAux⟩ := EarlyEnds.same_marked_exception H P.geometry.sweep
    ⟨hE,hGood⟩ hm hq hGate hGap hL hR
  refine ⟨v,hv,?_⟩
  intro h m' hh hm'
  obtain rfl := Option.some.inj (hC.symm.trans hh)
  obtain rfl := Option.some.inj (hm.symm.trans hm')
  exact hAux

/-- The original seed used by a required deep sender, including its
marked-contact auxiliary agreement and the middle-sender condition. -/
theorem needed_seed (hWhole : P.run.Reach f e) (hs : P.run.Reach f s) (hse : s < e)
    (hNeed : P.NeedsDeep f s)
    (hMiddle : P.middle f s → ¬ P.E.headFault f s ∧ P.contactOrigin f s = none) :
    ∃ (v : ℤ → α) (mid : Bool), P.E.η f s = none ∧ ¬ P.E.headFault f s ∧
      P.E.seed f (P.E.center s) = some v ∧
      (∀ t m, P.contactOrigin f s = some t → P.E.η f t = some m →
        P.E.adjustmentSeed f (m+P.E.auxiliary) = some v) ∧
      (mid = true → P.contactOrigin f s = none ∧ Near P.E v P.Δ s ∧
        (∃ q, (P.E.evaluate f s).disagreement = some q ∧ AgreesOn f v (s+P.I) q) ∧ P.middle f s) ∧
      ((P.E.evaluate f s).regular = false ∨
        (∃ t, P.contactOrigin f s = some t ∧ MarkedException P.E f s t) ∨
        (mid = true ∧ P.middle f s)) := by
  cases hNeed with
  | restart hr hh =>
    have hNo := EarlyEnds.no_marker (A := P.E) P.geometry.sweep (.inl hr) hh
    obtain ⟨v,hv⟩ := P.E.seed_of_no_marker hNo
    exact ⟨v,false,hNo,hh,hv,P.restart_auxiliary hWhole hs hse hNo hv hr rfl,by simp,.inl hr⟩
  | marked t hc hm =>
    obtain ⟨v,hv,hAux⟩ := P.marked_auxiliary hc hm
    exact ⟨v,false,hm.2.2.1,hm.2.1,hv,hAux,by simp,.inr (.inl ⟨t,hc,hm⟩)⟩
  | middle hm =>
    obtain ⟨hh,hC⟩ := hMiddle hm
    have hm' := hm
    obtain ⟨_,hNo,v,q,hv,hq,_,hNear,hP⟩ := hm
    refine ⟨v,true,hNo,hh,hv,?_,fun _ => ⟨hC,hNear,⟨q,hq,hP⟩,hm'⟩,.inr (.inr ⟨rfl,hm'⟩)⟩
    intro t m ht _
    rw [hC] at ht
    cases ht


theorem classified_disagreement {q : ℤ} {mid : Bool}
    (hNo : P.E.η f s = none) (hSeed : P.E.seed f (P.E.center s) = some v)
    (hq : MarkerSearch.FirstAfter {z | f z ≠ v z} (P.E.center s) q)
    (hClass : (P.E.evaluate f s).regular = false ∨
      (∃ t, P.contactOrigin f s = some t ∧ MarkedException P.E f s t) ∨
      (mid = true ∧ P.middle f s)) :
    let d := data P.E f v s (P.contactOrigin f s)
    (P.E.evaluate f s).regular = false ∨
      (d.row = .marked ∧ P.E.scale.restartLength - 19*P.E.scale.width ≤ q-d.base) ∨
      (mid = true ∧ 65*P.E.scale.restartLength ≤ 100*(q-P.E.normalize v s) ∧
        (P.E.evaluate f s).regular = true) := by
  dsimp only
  have hRel (hr : (P.E.evaluate f s).regular = true) :
      (P.E.evaluate f s).disagreement = some q := by
    obtain ⟨q',_,hq',_,he,_,_⟩ := DeepKeep.unmarked_regular_data hNo hSeed hr
    have := MarkerSearch.firstAfter_unique hq (mismatch_found hq').1
    rwa [← this] at he
  rcases hClass with hr | ⟨t,hC,⟨hExc,_,_,hMark,z,hZ,hGate⟩⟩ | ⟨hMid,hM⟩
  · exact .inl hr
  · have hQ := Option.some.inj ((hRel hExc.1).symm.trans hZ)
    subst z
    obtain ⟨m,hm⟩ := Option.ne_none_iff_exists'.mp hMark
    rw [hC,data_marked P.E hm]
    rw [EarlyEnds.headBase_marked hm] at hGate
    exact .inr (.inl ⟨rfl,hGate⟩)
  · obtain ⟨hEx,_,w,z,hw,hz,hFar,_,_⟩ := hM
    have hQ := Option.some.inj ((hRel hEx.1).symm.trans hz)
    have hv := Option.some.inj (hSeed.symm.trans hw)
    subst z w
    exact .inr (.inr ⟨hMid,hFar,hEx.1⟩)

end StarHeight.EarlyPlan.Program
