module

public import StarHeight.ParamsDeepTests
public import StarHeight.ParamsDeepPath
public import StarHeight.DeepLanguageTransport
public import StarHeight.EpisodeEarlyProgram

/-! Local reading and translation of the concrete deep tests. -/

@[expose] public section

open OAI.GeneralizedStarHeight LocalMarkers RightRegular
open StarHeight.EarlyPlan StarHeight.EpisodeTerminal StarHeight.EpisodeOuter StarHeight.DeepLanguage
open StarHeight.DeepLocal StarHeight.DeepHead StarHeight.DeepTracking
open scoped Classical

namespace StarHeight.Params.EarlyScales.Concrete

variable {α M : Type*} [Fintype α] [Nonempty α] [Monoid M] [Fintype M]
  {g K r : ℕ} [NeZero g]
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j}
  {T : FreeMonoid α →* M} {E : ℤ} (B : Concrete S S.clockCorrection T E)
  (hIndex : ∀ a, j a = a.2.1.j)
  (β : EarlyState.Shift M (EarlyState.Space M) (ZMod 2) g)
  (F : (ℤ → α) → ℤ → EarlyState.Frame M) (σ : List α → V M)
  (βₒ : (Fin g → Entry M) → V M)

local notation "D" => B.clocks.terminalSizes
local notation "Q" => B.clocks.placement
local notation "P" => B.program hIndex β F σ
local notation "X" => B.tests hIndex β F σ βₒ
local notation "U" => B.clocks.normalization B.phases E
local notation "A" => B.terminalBase
local notation "π" => ((2:ℤ)^r*B.ell)

omit [Fintype α] [Nonempty α] in
private theorem shift_eq (v : ℤ → α) (a : ℤ) :
    StreamShift.shift v a = shiftStream v (-a) := by
  funext x
  simp [StreamShift.shift,shiftStream,sub_eq_add_neg]

omit [Nonempty α] [NeZero g] in
theorem programCovariant : (P).E.Covariant := by
  have hn (v : ℤ → α) (s a : ℤ) :
      (A).normalize (StreamShift.shift v a) (s+a) = (A).normalize v s+a := by
    change (U).normalize (StreamShift.shift v a) (s+a) = (U).normalize v s+a
    rw [shift_eq,(U).normalize_translate]
    simp
  refine ⟨hn,?_,(Q).localFault_translate,?_⟩
  · intro v v' a
    change TemplatePhases.adjustmentFn B.adjust (StreamShift.shift v a) (StreamShift.shift v' a) =
      TemplatePhases.adjustmentFn B.adjust v v'
    rw [shift_eq,shift_eq]
    exact TemplatePhases.adjustmentFn_translate B.adjust v v' (-a) (-a)
  · intro f s a
    exact B.scheme.contact_translate (A) f s a hn (fun t => (Q).localFault_translate f t a)

omit [Nonempty α] in
theorem testsCovariant
    (hSend : ∀ i f v s state t, (X).payload.send i f v s state →
      (X).payload.send i (shiftStream f t) (shiftStream v t) (s-t) state)
    (hReceive : ∀ i f v k b kind state t, (X).payload.receive i f v k b kind state →
      (X).payload.receive i (shiftStream f t) (shiftStream v t) (k-t) (b-t) kind state) :
    (X).Covariant := by
  have hCov := B.programCovariant hIndex β F σ
  refine ⟨hCov,?_,B.tests_positions_shift hIndex β F σ βₒ,fun _ _ => rfl,
    B.tests_normalization_shift hIndex β F σ βₒ,?_,hSend,hReceive⟩
  · intro v t k hk
    exact (B.phases.legal_shift v k t).mpr hk
  · intro f s t
    change (P).contactOrigin (shiftStream f t) (s-t) = ((P).contactOrigin f s).map (·-t)
    simpa only [shift_eq,neg_neg,sub_eq_add_neg] using (P).contactOrigin_translate hCov f s (-t)

omit [Nonempty α] [NeZero g] in
theorem deepHeadVisible {s l b : ℤ}
    (hl : l ≤ s+B.clocks.lag) (hb : s+B.frontHead ≤ b) :
    (P).E.HeadVisible s l b := by
  have hEnd : s+B.clocks.lag+(D).head α ≤ b := by
    unfold frontHead at hb
    omega
  have hv := (D).head_visible (U) rfl B.clocks.lag B.ell B.restart
    B.clocks.final.clock B.clocks.spec.W (Q).localFault (TemplatePhases.adjustmentFn B.adjust)
    (s := s) (l := l) (b := b)
    (by have := (D).outerHead_nonneg; have := (D).span_nonneg; omega) hEnd
  exact ⟨hv.search,hv.aux_left,hv.aux_right⟩

set_option maxHeartbeats 1400000 in
omit [Nonempty α] [NeZero g] in
theorem deepHeadWindow {f f' : ℤ → α} {s l b : ℤ}
    (hl : l+6*S.margin+1 ≤ s+B.clocks.lag) (hb : s+B.frontHead ≤ b)
    (h : AgreesOn f f' l b) :
    HeadWindow (P).E f f' s l b ∧ (P).S.contact (P).A f s = (P).S.contact (P).A f' s := by
  have hM := S.margin_pos
  have hEnd : s+B.clocks.lag+(D).head α ≤ b := by
    unfold frontHead at hb
    omega
  have hVis : B.scheme.Visible (A) s l b :=
    S.scheme_visible (Q) (by positivity) (U) rfl B.ell B.restart
      B.clocks.final.clock B.clocks.spec.W (TemplatePhases.adjustmentFn B.adjust)
      rfl hl hEnd
  have hHead : (Q).lastOffset+2*S.margin ≤ (D).head α := by
    have hSpan := (D).span_nonneg
    have hWidth := (D).width_nonneg
    have hR := (Int.natCast_nonneg _).trans ((D).rule α).radius_ge
    have hAdj : (0 : ℤ) ≤ (D).adjustLength := by positivity
    have hSeed : (0 : ℤ) ≤ (D).seedLength := by positivity
    have hA : 0 ≤ (D).auxiliary := by unfold TerminalSizes.auxiliary; omega
    unfold TerminalSizes.head TerminalSizes.offset
    change (Q).lastOffset+2*S.margin ≤ (Q).lastOffset+2*(D).span+10*S.margin+
      (D).searchWidth+((D).rule α).r+1+(D).searchWidth+((D).rule α).r+
      (D).auxiliary+(D).adjustLength+(D).seedLength+(D).span+10*S.margin+1
    omega
  have hLocal (t : ℤ) (ht : |t-s| ≤ 2*B.scheme.H) :
      (A).localFault f (t+(A).lag) ↔ (A).localFault f' (t+(A).lag) := by
    change |t-s| ≤ 2*S.margin at ht
    obtain ⟨hlo,hhi⟩ := abs_le.mp ht
    change (Q).localFault f (t+B.clocks.lag) ↔ (Q).localFault f' (t+B.clocks.lag)
    exact (Q).localFault_congr (by omega) (by omega) h
  have hFault (t : ℤ) (ht : |t-s| ≤ 2*B.scheme.H) :
      (A).headFault f t ↔ (A).headFault f' t :=
    (A).headFault_congr (Q).lastOffset_nonneg (hVis.searches _ ht) h (hLocal _ ht)
  refine ⟨⟨B.deepHeadVisible hIndex β F σ (by omega) hb,
    hFault s (by change |s-s| ≤ 2*S.margin; rw [sub_self,abs_zero]; positivity),
    B.scheme.contact_congr (A) hVis (Q).lastOffset_nonneg h hLocal⟩,?_⟩
  have hc := B.scheme.first_compare (A) (f := f) (f' := f') (s := s) (a := 0)
    (fun t ht => by simpa only [add_zero] using hFault t ht)
    (fun i t z ht => by
      simpa only [add_zero] using
        ((B.scheme.band i).read_congr _ B.scheme.nonneg (hVis.band _ _ ht) h z).symm)
  have he := hc.contact (B.scheme.C.placed_four B.scheme.move)
  change B.scheme.contact (A) f' (s+0) = (B.scheme.contact (A) f s).map _ at he
  change B.scheme.contact (A) f s = B.scheme.contact (A) f' s
  simpa using he.symm

set_option maxHeartbeats 1100000 in
omit [Nonempty α] in
theorem deepSendRoom (hE : 0 ≤ E) {f v : ℤ → α} {s k : ℤ} {state i}
    (hs : (X).SendAt f v s k state i) : s+B.frontHead+6*S.margin ≤ k := by
  have hSender := hs.2.2.2.1
  let w : ShortStream α (D).spacing := ⟨v,((P).E.seed_spec.mp hSender.seed).1⟩
  have hOffset : (B.streamFields v).offset i = B.offsets w.template i := B.streamFields_offset w i
  have hWidth := B.path_width hIndex β F σ
  have hBase : s-5*(P).E.scale.width ≤ (data (P).E f v s ((P).contactOrigin f s)).base :=
    (sender_base_range (P).geometry.bounds hSender).1
  have hk := hs.2.1
  change k = (data (P).E f v s ((P).contactOrigin f s)).base + (B.streamFields v).offset i at hk
  have hN := B.restart_large
  have hOff := (B.offset_actual w.template i).2.2.2.1
  have hHead := (B.frontHead_le_stride hE).trans B.stride_le_width
  have hM := S.margin_pos
  have hMp : S.margin ≤ π := by
    have h := B.adjust_room
    have hd : 0 ≤ ((D).adjustLength : ℤ) := by positivity
    omega
  rw [hWidth] at hBase
  rw [hOffset] at hk
  omega

set_option maxHeartbeats 1100000 in
omit [Nonempty α] in
theorem deepSenderWindows (hE : 0 ≤ E)
    {f f' v : ℤ → α} {s k : ℤ} {state i}
    (hs : (X).SendAt f v s k state i) (h : AgreesOn f f' s k) :
    SendWindow (P).E f f' s k (P).I ((P).contactOrigin f s) ∧
      (P).S.contact (P).A f s = (P).S.contact (P).A f' s := by
  have hFit := B.deepSendRoom hIndex β F σ βₒ hE hs
  have hLag := B.clocks.lag_larger
  have hEarly := S.earlyEnd_nonneg
  have hAdj : 0 ≤ ((D).adjustLength : ℤ) := by positivity
  have hM := S.margin_pos
  obtain ⟨hW,hContact⟩ := B.deepHeadWindow hIndex β F σ (s := s) (l := s) (b := k)
    (by omega) (by omega) h
  refine ⟨⟨hW,?_,?_⟩,hContact⟩
  · intro t ht
    have ht := ((P).contactOrigin_spec ht).2.1
    change |t-s| ≤ S.margin at ht
    obtain ⟨hl,hr⟩ := abs_le.mp ht
    exact B.deepHeadVisible hIndex β F σ (by omega) (by omega)
  · rw [B.path_early hIndex β F σ]
    exact hEarly

private theorem absorb_end {γ V₀ : Type*} [AddCommGroup V₀] {A₀ : Parameters γ V₀}
    {f : ℤ → γ} {fields : DeepStop.Fields} {base G e b : ℤ} {next : ℤ → Prop}
    {q : Option ℤ} (h : DeepStop.Stops A₀ f fields base G e next q .absorb b) :
    (A₀.evaluate f (base+A₀.scale.restartLength)).ending = b := by
  cases h
  rfl

set_option maxHeartbeats 1100000 in
omit [Nonempty α] in
theorem deepReceiverWindow (hE : 0 ≤ E)
    {f f' v : ℤ → α} {k b e : ℤ} {mode p state i kind}
    (hs : (X).ReceiveAt f v k b e mode p state i kind)
    (h : AgreesOn f f' k e) (hbe : b ≤ e) (hk : kind = .absorb) :
    HeadWindow (P).E f f' (k-(B.streamFields v).offset i+B.restart) k e := by
  let w : ShortStream α (D).spacing := ⟨v,hs.1.period⟩
  let z := k-(B.streamFields v).offset i+B.restart
  have hEnd : ((P).E.evaluate f z).ending = b := by
    have hStop := hs.1.stopped
    rw [hk] at hStop
    exact absorb_end hStop
  have hWidth := B.path_width hIndex β F σ
  have hOffset : (B.streamFields v).offset i = B.offsets w.template i := B.streamFields_offset w i
  have hOff := (B.offset_actual w.template i).2.2.2.2
  have hN := B.restart_large
  have hπ : 0 < π := by have := B.ell_pos; positivity
  have hHead := (B.frontHead_le_stride hE).trans B.stride_le_width
  have hLag := B.clocks.lag_larger
  have hEarly := S.earlyEnd_nonneg
  have hAdj : 0 ≤ ((D).adjustLength : ℤ) := by positivity
  have hM := S.margin_pos
  have hLength := ((P).E.length_bounds (P).geometry.bounds f z).1
  change B.restart-11*(P).E.scale.width ≤ ((P).E.evaluate f z).ending-z at hLength
  rw [hWidth,hEnd] at hLength
  have hz : k ≤ z := by dsimp [z]; rw [hOffset]; omega
  exact (B.deepHeadWindow hIndex β F σ (s := z) (l := k) (b := e)
    (by omega) (by omega) h).1

omit [Nonempty α] in
theorem testsLocal (hE : 0 ≤ E)
    (hSend : ∀ f f' v s k state i, (X).SendAt f v s k state i → AgreesOn f f' s k →
      (X).payload.send i f' v s state)
    (hReceive : ∀ f f' v k b e mode p state i kind,
      (X).ReceiveAt f v k b e mode p state i kind → AgreesOn f f' k e → b ≤ e →
      (kind = .nextSender → b+(X).promiseMin ≤ e) → (X).payload.receive i f' v k b kind state) :
    (X).Local := by
  refine ⟨(P).geometry.bounds, B.path_adjustment_fit hIndex β F σ, ?_,?_,hSend,?_,hReceive⟩
  · intro f f' v s k state i sAt h
    exact (B.deepSenderWindows hIndex β F σ βₒ hE sAt h).1
  · intro f f' v s k state i sAt h
    exact congrArg (fun o : Option (ℤ × ℤ) => o.map Prod.snd)
      (B.deepSenderWindows hIndex β F σ βₒ hE sAt h).2
  · intro f f' v k b e mode p state i kind rAt h hbe hk
    exact B.deepReceiverWindow hIndex β F σ βₒ hE rAt h hbe hk

end StarHeight.Params.EarlyScales.Concrete
