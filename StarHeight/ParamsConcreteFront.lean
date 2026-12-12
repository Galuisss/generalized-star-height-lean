module

public import StarHeight.ParamsConcreteProgram
public import StarHeight.ParamsFrontPure
public import StarHeight.DeepNormalization

/-! Install the early-to-deep tracking law on the concrete periodic phases. -/

@[expose] public section

open OAI.GeneralizedStarHeight LocalMarkers RightRegular
open StarHeight.EarlyPlan StarHeight.EpisodeTerminal StarHeight.DeepStop
open scoped Classical

namespace StarHeight.Params.EarlyScales.Concrete

variable {α M : Type*} [Fintype α] [Monoid M] [Fintype M]
  {g K r k : ℕ} [NeZero g]
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j} {ε : Fin k → ℤ}
  {T : FreeMonoid α →* M} {E : ℤ} (B : Concrete S ε T E)

local notation "P" => B.clocks.placement
local notation "Q" => B.clocks.placement.placement.scales
local notation "D" => B.clocks.terminalSizes
local notation "π" => ((2:ℤ)^r*B.ell)
local notation "U" => (B.clocks.normalization B.phases E)
local notation "A" => B.terminalBase
local notation "X" => B.parameters

noncomputable def frontHead : ℤ := B.clocks.lag+(D).head α
noncomputable def trackingDistance : ℤ := 21*π
noncomputable def trackingTolerance : ℤ :=
  10*((P).lastOffset+(U).bound+B.frontHead+S.margin+S.rejectBound α+1)

include B in
theorem positions_nonempty : S.positions.Nonempty := by
  let k₀ : EarlyPlan.Key M g := ⟨0,0,0,fun _=>1,fun _=>0⟩
  let i : EarlyPlan.Slot M g K r := ⟨(false,k₀,0,false,0),fun _=>none⟩
  exact ⟨B.scheme.position i,B.scheme.mem i⟩

omit [NeZero g] in
theorem template_period_dvd_restart (c : Template α (D).spacing) : (c.period : ℤ) ∣ B.restart := by
  have hF := B.restart_periods c.period c.period_pos c.period_lt.le
  exact (by exact_mod_cast dvd_mul_right c.period (Fintype.card M).factorial :
    (c.period : ℤ) ∣ ((c.period*(Fintype.card M).factorial : ℕ) : ℤ)).trans hF

omit [NeZero g] in
theorem template_periodic (v : ShortStream α (D).spacing) :
    Function.Periodic v.val (v.template.period : ℤ) := by
  rw [←v.phase_spec]
  exact (periodic_shiftStream v.phase _).mpr v.template.representative.periodic

omit [NeZero g] in
theorem periodic_restart (v : ShortStream α (D).spacing) : Function.Periodic v.val B.restart :=
  periodic_of_dvd (B.template_periodic v) (B.template_period_dvd_restart _)

omit [NeZero g] in
theorem localFault_at_phase (v : ShortStream α (D).spacing) (s : ℤ) :
    (P).localFault v.val (s+B.clocks.lag) ↔ (P).localFault v.val s := by
  have hp := periodic_of_dvd (B.template_periodic v)
    (B.clocks.lag_periods v.template.period v.template.period_pos v.template.period_lt.le)
  have hs : StreamShift.shift v.val B.clocks.lag = v.val := by
    funext i
    simpa only [StreamShift.shift,sub_add_cancel] using (hp (i-B.clocks.lag)).symm
  have h := (P).localFault_translate v.val s B.clocks.lag
  rwa [hs] at h

omit [NeZero g] in
theorem span_lt_lead : (P).lastOffset < (U).lead := by
  change (P).lastOffset < B.clocks.lead E
  unfold ClockLayout.lead
  have := B.head_nonneg
  have := S.earlyEnd_nonneg
  have := S.earlyEnd_nonneg.trans B.clocks.early_le_lag
  have h : (0 : ℤ) ≤ S.rejectBound α := by positivity
  have h' := abs_nonneg E
  omega

omit [NeZero g] in
theorem frontHead_le_lead : B.frontHead ≤ (U).lead := by
  change B.frontHead ≤ B.clocks.lead E
  unfold frontHead ClockLayout.lead
  have := S.earlyEnd_nonneg
  have := (P).lastOffset_nonneg
  have h : (0 : ℤ) ≤ S.rejectBound α := by positivity
  have h' := abs_nonneg E
  omega

omit [NeZero g] in
theorem frontHead_le_stride (hE : 0 ≤ E) : B.frontHead ≤ (B.ell : ℤ) := by
  have h := B.ell_large
  unfold ClockLayout.separationRadius at h
  have hU : 0 ≤ (U).bound := by have := (U).lead_nonneg; unfold Normalization.bound; positivity
  have hL := S.earlyEnd_nonneg.trans B.clocks.early_le_lag
  have hH := B.head_nonneg
  have hS := (P).lastOffset_nonneg
  have hM := S.margin_pos
  have hA : (0 : ℤ) ≤ (D).adjustLength := by positivity
  have hR : (0 : ℤ) ≤ S.rejectBound α := by positivity
  unfold frontHead
  omega

omit [NeZero g] in
theorem stride_le_width : (B.ell : ℤ) ≤ π :=
  le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by decide))

omit [NeZero g] in
theorem center_offset_bounds : S.earlyEnd ≤ B.clocks.lag+(D).offset α ∧
    B.clocks.lag+(D).offset α ≤ B.frontHead := by
  have hL := B.clocks.early_le_lag
  have hs := (D).outerHead_nonneg
  have hW := (D).span_nonneg
  have hH := (D).H_nonneg
  have hR := (Int.natCast_nonneg _).trans ((D).rule α).radius_ge
  have hWidth := (D).width_nonneg
  have hAux : 0 ≤ (D).auxiliary := by unfold TerminalSizes.auxiliary; omega
  have ha : (0 : ℤ) ≤ (D).adjustLength := by positivity
  have hb : (0 : ℤ) ≤ (D).seedLength := by positivity
  unfold frontHead TerminalSizes.head TerminalSizes.offset
  omega

omit [NeZero g] in
theorem test_le_adjust : S.rejectBound α ≤ (D).adjustLength := by
  have hp₀ : (S.rejectBound α : ℤ) ≤ ((Q).extra α).preliminary := by
    change (S.rejectBound α : ℤ) ≤
      (((((Q).B : ℤ)*(Q).rightSlope α+(Q).rightSpan α+(Q).dA+(S.periodFloor+S.rejectBound α : ℕ)+1).toNat : ℕ) : ℤ)
    have hS : 0 ≤ (Q).rightSlope α := (P).referenceBands.slope_nonneg
    have hW := (Q).rightSpan_nonneg α
    have hn : 0 ≤ ((Q).B : ℤ)*(Q).rightSlope α+(Q).rightSpan α+(Q).dA+
        (S.periodFloor+S.rejectBound α : ℕ)+1 := by positivity
    rw [Int.toNat_of_nonneg hn]
    push_cast
    have hprod : 0 ≤ ((Q).B : ℤ)*(Q).rightSlope α := by positivity
    have h : (0 : ℤ) ≤ (Q).dA := by positivity
    omega
  have hEq := ((Q).extra α).spacing_eq
  have hA := ((Q).extra α).H_nonneg
  have hW := ((Q).extra α).span_nonneg
  have hL := ((Q).extra α).leftMax_nonneg
  have hp₁ : (S.rejectBound α : ℤ) ≤ ((Q).extra α).spacing := by omega
  have hD := (D).spacing_eq
  have hS := (D).slope_pos
  have h := (D).span_nonneg
  have h' := (D).H_nonneg
  have hd : 0 ≤ (((D).Be : ℤ)*(D).slope) := by positivity
  change ((D).spacing : ℤ) = 10*(((D).Be : ℤ)*(D).slope+(D).H+(D).span+((Q).extra α).spacing+1)+1 at hD
  have hD₀ : 1 ≤ ((D).spacing : ℤ) := by
    have h := (D).spacing_ge
    exact_mod_cast (show 1 ≤ (D).spacing by omega)
  have hAdj : ((D).spacing : ℤ) ≤ ((D).adjustLength : ℤ) := by
    unfold TerminalSizes.adjustLength
    push_cast
    have hh : ((D).spacing : ℤ) ≤ ((D).spacing : ℤ)^2 := by
      rw [pow_two]
      exact le_mul_of_one_le_right (by positivity) hD₀
    have hp : 0 ≤ ((D).monoidCard : ℤ)*(D).spacing := by positivity
    omega
  omega

omit [NeZero g] in
private theorem head_local_of_phase (v : ShortStream α (D).spacing)
    {f : ℤ → α} {s l b : ℤ} (hl : l ≤ s+B.clocks.lag) (hb : s+B.clocks.lag+(P).lastOffset ≤ b)
    (hAg : AgreesOn f v.val l b)
    (hClear : ¬ (P).localFault v.val s) :
    ¬ (A).localFault f (s+(A).lag) := by
  intro hf
  apply hClear
  apply (B.localFault_at_phase v s).mp
  exact ((P).localFault_congr hl hb hAg).mp hf

omit [NeZero g] in
theorem start_from_phase {f : ℤ → α} (v : ShortStream α (D).spacing) {s p : ℤ}
    (hp : p ∈ S.positions) (hv : B.phases.Legal v.val (s+p)) (hE : 0 ≤ E)
    (hAg : AgreesOn f v.val (s+p) (s+p+B.trackingDistance)) : FrontVeto.Start (X) f v.val s := by
  obtain ⟨hp₁,hp₂⟩ := S.position_room hp
  have hL := B.clocks.lag_larger
  have hH := S.margin_pos
  have hI := S.earlyEnd_nonneg
  have hAdj : (0 : ℤ) ≤ (D).adjustLength := by positivity
  have hSpan := (P).lastOffset_nonneg
  have hh := B.frontHead_le_stride hE
  have hPi := B.stride_le_width
  have hHd := B.head_ge
  have hP : 0 < π := by have := B.ell_pos; positivity
  have hU := B.normalization_room
  have hD : 0 ≤ (U).bound := by have := (U).lead_nonneg; unfold Normalization.bound; positivity
  apply head_start_from_pure B.scheme (A) v.property hAg hSpan
  · intro t ht a ha
    apply (D).displaced_search_visible (U) rfl B.clocks.lag B.ell B.restart
      B.clocks.final.clock B.clocks.spec.W (P).localFault (TemplatePhases.adjustmentFn B.adjust)
    · change s+p ≤ s+B.clocks.lag+(P).lastOffset
      omega
    · unfold trackingDistance
      unfold frontHead at hh
      omega
    · change |t-s| ≤ S.margin at ht
      change |t-s| ≤ 2*S.margin
      exact ht.trans (by omega)
    · exact ha
  · intro t ht
    have htt : |t-s| ≤ S.margin := by
      rcases ht with rfl|⟨a,ha,b,hb,rfl⟩
      · simpa only [sub_self,abs_zero] using hH.le
      · rw [show s+a-b-s=a-b by ring]
        exact S.positions_diameter ha hb
    obtain ⟨ht₁,ht₂⟩ := abs_le.mp htt
    have hlo : s+p ≤ t+B.clocks.lag := by omega
    have hhi : t+B.clocks.lag+(P).lastOffset ≤ s+p+B.trackingDistance := by
      unfold trackingDistance
      unfold frontHead at hh
      omega
    refine B.head_local_of_phase v hlo hhi hAg ?_
    by_cases h : v.template.period < S.periodFloor
    · have hShort := (shortPeriod_iff_template v).mpr h
      obtain ⟨q,hq,hq',hper⟩ := hShort
      exact (P).localFault_absent_of_short ⟨q,hq,hq'.trans_le B.floor_le_ordinary,hper⟩ t
    · rcases ht with rfl|⟨a,ha,b,hb,rfl⟩
      · have hc := (P).localFault_clear_before_legal B.phases S.positions B.legal_faults v
          (le_of_not_gt h) hv hp hp hp
        simpa only [add_sub_cancel_right,sub_self,add_zero] using hc
      · have hc := (P).localFault_clear_before_legal B.phases S.positions B.legal_faults v
          (le_of_not_gt h) hv hp ha hb
        simpa only [add_sub_cancel_right,add_sub_assoc] using hc

theorem full_from_phase {f : ℤ → α} (v : ShortStream α (D).spacing) {s : ℤ}
    (hv : B.phases.Standard v.val s) (hNorm : (U).normalize v.val s = s)
    (hAg : AgreesOn f v.val s (s+B.frontHead)) : StandardHead (X) f v.val s := by
  obtain ⟨p,hp⟩ := B.positions_nonempty
  have hL := B.clocks.lag_larger
  have hH := S.margin_pos
  have hI := S.earlyEnd_nonneg
  have hAdj : (0 : ℤ) ≤ (D).adjustLength := by positivity
  have hSpan := (P).lastOffset_nonneg
  have hHd := B.head_ge
  have hh : FrontVeto.Start (X) f v.val s := by
    apply head_start_from_pure B.scheme (A) v.property hAg hSpan
    · intro t ht a ha
      apply (D).displaced_search_visible (U) rfl B.clocks.lag B.ell B.restart
        B.clocks.final.clock B.clocks.spec.W (P).localFault (TemplatePhases.adjustmentFn B.adjust)
      · change s ≤ s+B.clocks.lag+(P).lastOffset
        omega
      · unfold frontHead
        omega
      · change |t-s| ≤ S.margin at ht
        change |t-s| ≤ 2*S.margin
        exact ht.trans (by omega)
      · exact ha
    · intro t ht
      have htt : |t-s| ≤ S.margin := by
        rcases ht with rfl|⟨a,ha,b,hb,rfl⟩
        · simpa only [sub_self,abs_zero] using hH.le
        · rw [show s+a-b-s=a-b by ring]
          exact S.positions_diameter ha hb
      have hRoom : (P).lastOffset+S.margin ≤ (D).head α := by
        unfold TerminalSizes.head TerminalSizes.offset
        have := (D).width_nonneg
        have := (Int.natCast_nonneg _).trans ((D).rule α).radius_ge
        have hSpan' := (D).span_nonneg
        have hA : 0 ≤ (D).auxiliary := by unfold TerminalSizes.auxiliary; omega
        have hS : (0 : ℤ) ≤ (D).seedLength := by positivity
        change (P).lastOffset+S.margin ≤ (P).lastOffset+2*(P).lastOffset+10*S.margin+_+_+1+_+_+_+_+_+
          (P).lastOffset+10*S.margin+1
        omega
      obtain ⟨ht₁,ht₂⟩ := abs_le.mp htt
      have hlo : s ≤ t+B.clocks.lag := by omega
      have hhi : t+B.clocks.lag+(P).lastOffset ≤ s+B.frontHead := by
        unfold frontHead
        omega
      refine B.head_local_of_phase v hlo hhi hAg ?_
      by_cases h : v.template.period < S.periodFloor
      · have hShort := (shortPeriod_iff_template v).mpr h
        obtain ⟨q,hq,hq',hper⟩ := hShort
        exact (P).localFault_absent_of_short ⟨q,hq,hq'.trans_le B.floor_le_ordinary,hper⟩ t
      · rcases ht with rfl|⟨a,ha,b,hb,rfl⟩
        · have hc := (P).localFault_clear_of_standard B.phases S.positions B.legal_faults v
            (le_of_not_gt h) hv hp hp hp hp
          simpa only [sub_self,add_zero] using hc
        · have hc := (P).localFault_clear_of_standard B.phases S.positions B.legal_faults v
            (le_of_not_gt h) hv ha hb hp hp
          simpa only [sub_self,add_zero,add_sub_assoc] using hc
  exact ⟨hh.no_marker,hh.no_anchor,hh.seed,hNorm,hh.head,hh.no_contact⟩

omit [NeZero g] in
theorem normalize_beyond_lead (v : ShortStream α (D).spacing) {s p : ℤ}
    (hlarge : ¬ DeepCross.ShortPeriod S.periodFloor v.val) (hp : p ∈ S.positions)
    (hlegal : B.phases.Legal v.val (s+p)) :
    (U).lead ≤ s-(U).normalize v.val s := by
  have hbig : S.periodFloor ≤ v.template.period :=
    le_of_not_gt fun h => hlarge ((shortPeriod_iff_template v).mpr h)
  have hS := B.phases.not_standard_of_legal_minus S.positions B.legal_early v hbig hlegal hp
  rw [add_sub_cancel_right] at hS
  have hRaw : ¬ (B.phases.standard v.template).isStandard (v.phase+s) :=
    fun h => hS ((B.phases.standard_iff_stream v s).mpr h)
  unfold Normalization.normalize
  rw [dite_eq_left v.property]
  change (U).lead ≤ s-(s+(U).offset v.template (v.phase+s))
  unfold Normalization.offset StandardPhase.displacement
  change ¬ ((U).phase v.template).isStandard (v.phase+s) at hRaw
  rw [ite_eq_right hRaw]
  have h := (Classical.choose_spec (StandardPhase.adjustmentExists
    ((U).phase v.template) (U).periodMod_pos (U).endpointMod_pos v.template.period_pos
      ((U).coprime _) (U).lead (v.phase+s))).2.1
  omega

omit [NeZero g] in
theorem rotation_clock (v u : ShortStream α (D).spacing) {k q p : ℤ}
    (hp : p ∈ S.positions) (hv : B.phases.Legal v.val k) (hu : B.phases.Legal u.val k)
    (hq : MarkerSearch.FirstAfter {i | v.val i ≠ u.val i} k q) :
    (X).clock (q-k+p+(X).adjustment v.val u.val-(X).lag) ∉ (X).badClock := by
  have hl := B.phases.disagreement_of_legal hv hu hq
  have hclock := (B.adjust_safe _ _ _ hl).1 p hp
  change B.clocks.final.clock (q-k+p+TemplatePhases.adjustmentFn B.adjust v.val u.val-B.clocks.lag) ∉
    B.clocks.spec.W
  rw [map_sub,B.clocks.clock_lag,sub_zero]
  unfold TemplatePhases.adjustmentFn
  rw [dite_eq_left v.property,dite_eq_left u.property,
    show q-k+p+B.adjust v.template u.template = q-k+(p+B.adjust v.template u.template) by ring]
  exact hclock

omit [NeZero g] in
theorem adjustment_bound (f v : ℤ → α) (q : ℤ) :
    0 ≤ (X).adjustedAnchor f v q-q ∧ (X).adjustedAnchor f v q-q ≤ S.compensationLimit := by
  unfold Parameters.adjustedAnchor
  split
  · rename_i u he
    change 0 ≤ q+TemplatePhases.adjustmentFn B.adjust v u-q ∧
      q+TemplatePhases.adjustmentFn B.adjust v u-q ≤ (S.compensationLimit : ℤ)
    unfold TemplatePhases.adjustmentFn
    split_ifs <;> try simp
    exact B.adjust_range _ _
  · simp

omit [NeZero g] in
theorem preliminary_clock {p a : ℤ} (hp : p ∈ S.positions) (ha : 0 ≤ a)
    (hb : a ≤ S.rejectBound α+S.compensationLimit) :
    (X).clock (p+a-(X).lag) ∉ (X).badClock := by
  have hnat : a.toNat ≤ S.rejectBound α+S.compensationLimit := by omega
  have he := early_mem_clockList hp hnat
  rw [Int.toNat_of_nonneg ha] at he
  change B.clocks.final.clock (p+a-B.clocks.lag) ∉ B.clocks.spec.W
  rw [map_sub,B.clocks.clock_lag,sub_zero]
  exact B.clocks.final.avoided _ (Finset.mem_union_left _ he)

set_option maxHeartbeats 1400000 in
noncomputable def frontLaw (hE : 0 ≤ E)
    (hIndex : ∀ a, j a = a.2.1.j)
    (β : EarlyState.Shift M (EarlyState.Space M) (ZMod 2) g)
    (F : (ℤ → α) → ℤ → EarlyState.Frame M) (σ : List α → V M)
    (allow : (ℤ → α) → ℤ → ℤ → Prop)
    (hreject : ∀ f k b, S.rejects f k → ¬ allow f k b) :
    (B.program hIndex β F σ).FrontLaw B.phases.Legal allow B.trackingDistance B.trackingTolerance B.clocks.final.period := by
  let J := B.program hIndex β F σ
  have hI : J.I = S.earlyEnd := by
    unfold Program.I
    change B.recordLayout.boundary (Fin.last g) = S.earlyEnd
    rw [B.recordLayout_boundary]
    rfl
  have hBounds : J.E.Bounds := B.matchBounds.bounds
  have hWidth : J.E.scale.width = π := by
    change ((2^r : ℕ) : ℤ)*(B.ell : ℤ) = _
    push_cast
    rfl
  have hRestart : J.E.scale.restartLength = B.restart := rfl
  have hStop : J.E.scale.stop = B.restart-12*π := by
    unfold EpisodeEndpoint.Scale.stop
    rw [hWidth,hRestart]
  have hStride : J.E.scale.stride = B.ell := rfl
  have hCenter (s : ℤ) : J.E.center s = s+B.clocks.lag+(D).offset α := rfl
  have hU : J.E.normalizationBound = (U).bound := rfl
  have hAdj : J.E.adjustLength = (D).adjustLength := rfl
  have hS : J.E.span = (P).lastOffset := rfl
  have hπ : 0 < π := by have := B.ell_pos; positivity
  have hSpan := (P).lastOffset_nonneg
  have hHigh := B.restart_large
  have hHead := B.frontHead_le_stride hE
  have hπ₀ := B.stride_le_width
  have hCenterB := B.center_offset_bounds
  have hNear := B.normalization_room
  have hNorm : 0 ≤ (U).bound := by have := (U).lead_nonneg; unfold Normalization.bound; positivity
  have hAdj0 := B.adjust_room
  have hHG := S.margin_pos
  have hI₀ := S.earlyEnd_nonneg
  have hLength : ∀ v : ℤ → α, DeepCross.ShortPeriod J.E.searches.d v → Function.Periodic v (B.restart.toNat : ℤ) := by
    intro v hv
    rw [B.restart_cast]
    exact B.periodic_restart ⟨v,hv⟩
  have hAr : FrontVeto.Arithmetic J.E B.trackingDistance B.trackingTolerance B.clocks.final.period J.E.normalizationBound := by
    refine ⟨hBounds,?_ ,?_ ,?_ ,?_ ,B.clocks.final.periodic,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
    · rw [hWidth,hRestart]
      omega
    · rw [hWidth]
      exact le_rfl
    · rw [hStride,hWidth]
      exact dvd_mul_left _ _
    · rw [hWidth,hRestart]
      have he := B.restart_modulus
      push_cast at he
      exact he
    · rw [hRestart]
      exact B.clocks.final.clock_of_dvd B.restart_clock
    · exact normalization_clock_dvd (U)
    · rw [hS,hU]
      unfold trackingTolerance
      have hP : 0 ≤ B.frontHead := by
        unfold frontHead
        have := S.earlyEnd_nonneg.trans B.clocks.early_le_lag
        have := B.head_nonneg
        omega
      have hR : (0 : ℤ) ≤ S.rejectBound α := by positivity
      omega
    · rw [hU]
      exact hNorm
    · rw [hU]
      unfold trackingDistance
      omega
    · intro s
      rw [hCenter]
      unfold trackingDistance
      omega
  refine {
    arithmetic := hAr
    small := B.smallWindows hIndex β F σ
    span := hSpan
    short := by rw [hStop]; unfold trackingDistance; omega
    room := by rw [hAdj]; unfold trackingDistance; omega
    covariant := ?_
    turns := hLength
    next := ?_
    standard := ?_
    normalized := fun v _ s => DeepNormalization.normalize_idempotent (U) v s
    offset := ?_
    ordinary := ?_
    head := ?_
    headSize := B.frontHead
    headBound := by unfold trackingDistance; omega
    full := ?_
    displaced := ?_
    after_span := ?_
    head_end := ?_
    far := ?_
    early := by rw [hStride,hRestart,hWidth]; omega
    rotation := ?_
    testLength := S.rejectBound α
    test_short := by rw [hAdj]; exact_mod_cast B.test_le_adjust
    extra := S.compensationLimit
    adjust := B.adjustment_bound
    clock := fun p hp _ ha hb => B.preliminary_clock hp ha hb
    rejection := ?_ }
  · intro v k
    have h := B.phases.legal_shift v k k
    change B.phases.Legal v k ↔ B.phases.Legal (shiftStream v k) 0
    simpa only [sub_self] using h.symm
  · intro v k hv hk
    let w : ShortStream α (D).spacing := ⟨v,hv⟩
    rw [B.restart_cast]
    exact (B.phases.legal_add_period w k B.restart (B.template_period_dvd_restart _)).mpr hk
  · intro v hv s hs
    rw [B.restart_cast]
    change (U).normalize v (s+B.restart)=s+B.restart
    rw [DeepNormalization.normalize_period (U) (B.periodic_restart ⟨v,hv⟩)]
    exact congrArg (·+B.restart) hs
  · intro p hp
    rw [hI]
    have hr := S.position_room hp
    exact ⟨hr.1,by omega⟩
  · intro s
    rw [hI,hCenter]
    omega
  · intro f v s p hp hv hl hAg
    exact B.start_from_phase ⟨v,hv⟩ hp hl hE hAg
  · intro f v s hv hs hAg
    let w : ShortStream α (D).spacing := ⟨v,hv⟩
    have hStd := B.phases.standard_normalize (U) rfl (fun _ => HEq.rfl) w s
    change (U).normalize w.val s = s at hs
    rw [hs] at hStd
    exact B.full_from_phase w hStd hs hAg
  · intro v s p hp hv hn hl
    exact B.frontHead_le_lead.trans (B.normalize_beyond_lead ⟨v,hv⟩ hn hp hl)
  · intro v s p hp hv hn hl
    exact B.span_lt_lead.trans_le (B.normalize_beyond_lead ⟨v,hv⟩ hn hp hl)
  · intro s
    rw [hCenter]
    omega
  · rw [hI,hU,hAdj,hS,hStride]
    have h := B.ell_large
    unfold ClockLayout.separationRadius at h
    have hL := S.earlyEnd_nonneg.trans B.clocks.early_le_lag
    have hLE := B.clocks.early_le_lag
    have hR := B.head_nonneg
    have hAd : (0 : ℤ) ≤ (D).adjustLength := by positivity
    have hReject : (0 : ℤ) ≤ S.rejectBound α := by positivity
    omega
  · intro v u k p q hp hv hu hV hU hFirst
    exact B.rotation_clock ⟨v,hv⟩ ⟨u,hu⟩ hp hV hU hFirst
  · intro f v k b hv hn hLegal hAg
    have hLarge : S.periodFloor ≤ (ShortStream.template (⟨v,hv⟩ : ShortStream α (D).spacing)).period :=
      le_of_not_gt fun h => hn ((shortPeriod_iff_template _).mpr h)
    have hRej := S.rejects_of_legal B.phases B.legal_reject ⟨v,hv⟩ hLarge hLegal
    exact hreject f k b ((S.rejects_congr hAg).mpr hRej)

end StarHeight.Params.EarlyScales.Concrete
