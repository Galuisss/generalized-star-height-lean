module

public import StarHeight.ParamsConcreteDeep
public import StarHeight.ParamsConcreteBounds
public import StarHeight.DeepVetoPlan

/-! Physical width, clock and phase bounds for the deep-to-early test. -/

@[expose] public section

open OAI.GeneralizedStarHeight LocalMarkers
open StarHeight.DeepFilter StarHeight.DeepHead StarHeight.DeepTracking
open StarHeight.EpisodeTerminal StarHeight.EpisodeDeep
open scoped Classical

namespace StarHeight.Params.EarlyScales.Concrete

variable {α M : Type*} [Fintype α] [Nonempty α] [Monoid M] [Fintype M]
  {g K r : ℕ} [NeZero g]
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j}
  {T : FreeMonoid α →* M} {E : ℤ} (B : Concrete S S.clockCorrection T E)

local notation "P" => B.clocks.placement
local notation "D" => B.clocks.terminalSizes
local notation "π" => ((2:ℤ)^r*B.ell)
local notation "A" => B.parameters
local notation "U" => (B.clocks.normalization B.phases E)

noncomputable def markerSpan : ℤ := B.frontHead

noncomputable def baseVariation : ℤ := S.margin+2*(U).bound+B.markerSpan

noncomputable def roughTolerance : ℤ := (P).lastOffset+(U).bound+B.baseVariation

omit [Nonempty α] [NeZero g] in
theorem markerSpan_nonneg : 0 ≤ B.markerSpan := by
  unfold markerSpan frontHead
  have := B.head_nonneg
  have := S.earlyEnd_nonneg.trans B.clocks.early_le_lag
  omega

omit [Nonempty α] [NeZero g] in
theorem markerSpan_le_head : B.markerSpan ≤ B.frontHead := le_rfl

omit [Nonempty α] [NeZero g] in
theorem normalizationBound_nonneg : 0 ≤ (U).bound := by
  unfold Normalization.bound
  have := (U).lead_nonneg
  positivity

omit [Nonempty α] [NeZero g] in
theorem baseVariation_nonneg : 0 ≤ B.baseVariation := by
  unfold baseVariation
  have := S.margin_pos
  have := B.markerSpan_nonneg
  have := B.normalizationBound_nonneg
  omega

omit [Nonempty α] [NeZero g] in
theorem fine_width :
    (P).lastOffset+2*(U).bound+B.markerSpan ≤ B.trackingTolerance := by
  unfold trackingTolerance
  have := B.markerSpan_le_head
  have := B.markerSpan_nonneg
  have := B.normalizationBound_nonneg
  have := S.margin_pos
  have := (P).lastOffset_nonneg
  have h : (0 : ℤ) ≤ S.rejectBound α := by positivity
  omega

omit [Nonempty α] [NeZero g] in
theorem rough_width (hE : 0 ≤ E) :
    B.roughTolerance+max (S.rejectBound α : ℤ) (D).adjustLength ≤
      B.clocks.separationRadius B.phases E := by
  unfold roughTolerance baseVariation ClockLayout.separationRadius
  have hR := B.markerSpan_le_head
  unfold frontHead at hR
  have := B.markerSpan_nonneg
  have := B.normalizationBound_nonneg
  have := S.margin_pos
  have := (P).lastOffset_nonneg
  have := B.head_nonneg
  have := S.earlyEnd_nonneg.trans B.clocks.early_le_lag
  have h : (0 : ℤ) ≤ S.rejectBound α := by positivity
  have ha : (0 : ℤ) ≤ (D).adjustLength := by positivity
  omega

omit [Nonempty α] [NeZero g] in
theorem marker_room {f : ℤ → α} {h m : ℤ} (hM : (A).η f h = some m) :
    |m-h| ≤ B.markerSpan := by
  have hp := ((EndSearch.search_some (A).searches.B_pos (A).searches.S_nonneg).mp hM).1
  have hSize := hp.2.trans (EndSearch.width_bounds (A).searches.B_pos (A).searches.S_nonneg).2
  have hv := (A).searches.small_width_le
  have hRoom := B.markerSpan_le_head
  have hHead := B.center_offset_bounds.2
  -- Here the needed radius is around the search center.
  change |m-(A).center h| ≤ _ at hSize
  have hRe : 0 ≤ B.clocks.lag+(D).offset α := by have := S.earlyEnd_nonneg; have := B.center_offset_bounds.1; omega
  have hHead' : B.clocks.lag+(D).offset α+(D).searchWidth ≤ B.frontHead := by
    unfold frontHead TerminalSizes.head
    have := (D).width_nonneg
    have := (D).span_nonneg
    have := (D).H_nonneg
    have hR := (Int.natCast_nonneg _).trans ((D).rule α).radius_ge
    have hA : 0 ≤ (D).auxiliary := by unfold TerminalSizes.auxiliary; omega
    have hAdj : (0 : ℤ) ≤ (D).adjustLength := by positivity
    have hK : (0 : ℤ) ≤ (D).seedLength := by positivity
    omega
  have hRad : |m-(A).center h| ≤ (D).searchWidth := hSize.trans hv
  obtain ⟨hLo,hHi⟩ := abs_le.mp hRad
  change -(D).searchWidth ≤ m-(h+B.clocks.lag+(D).offset α) at hLo
  change m-(h+B.clocks.lag+(D).offset α) ≤ (D).searchWidth at hHi
  unfold markerSpan
  exact abs_le.mpr ⟨by omega,by omega⟩

end StarHeight.Params.EarlyScales.Concrete

namespace StarHeight.Params.EarlyScales.Concrete

open OAI.GeneralizedStarHeight LocalMarkers
open StarHeight.DeepFilter StarHeight.DeepHead StarHeight.DeepTracking
open StarHeight.EpisodeTerminal StarHeight.EpisodeDeep StarHeight.DeepPhysicalSeparation StarHeight.DeepStop
open scoped Classical

variable {α M : Type*} [Fintype α] [Nonempty α] [Monoid M] [Fintype M]
  {g K r : ℕ} [NeZero g]
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j}
  {T : FreeMonoid α →* M} {E : ℤ} (B : Concrete S S.clockCorrection T E)

local notation "P" => B.clocks.placement
local notation "D" => B.clocks.terminalSizes
local notation "π" => ((2:ℤ)^r*B.ell)
local notation "A" => B.parameters
local notation "U" => (B.clocks.normalization B.phases E)

omit [Nonempty α] [NeZero g] in
private theorem width_value : (A).scale.width = π := by
  change ((2^r : ℕ) : ℤ)*B.ell = _
  push_cast
  rfl

omit [Nonempty α] [NeZero g] in
theorem deep_width_dvd : (A).scale.width ∣ (A).scale.restartLength := by
  rw [B.width_value]
  have h := B.restart_modulus
  push_cast at h
  exact h

omit [Nonempty α] [NeZero g] in
theorem data_normalized {f v : ℤ → α} {s offset I : ℤ} {Δ : Set ℤ}
    {contact : Option ℤ} {middle : Bool}
    (H : Sender (A) f v B.phases.Legal Δ I s offset contact middle) :
    (U).normalize v ((data (A) f v s contact).base) = (data (A) f v s contact).base := by
  cases he : contact with
  | none => exact DeepNormalization.normalize_idempotent (U) v s
  | some t =>
    cases hm : (A).η f t with
    | none =>
      rw [data_unmarked (A) hm]
      exact DeepNormalization.normalize_idempotent (U) v t
    | some m =>
      rw [data_marked (A) hm,marked_base_eq_of_auxiliary (A) (H.auxiliary_agrees t m he hm)]
      exact DeepNormalization.normalize_idempotent (U) v _

omit [Nonempty α] [NeZero g] in
theorem contact_base_geometry {f : ℤ → α} (v : ShortStream α (D).spacing) {s offset I : ℤ}
    {Δ : Set ℤ} {contact : Option ℤ} {middle : Bool}
    (hΔ : ∀ x ∈ Δ, |x| ≤ S.margin)
    (H : Sender (A) f v.val B.phases.Legal Δ I s offset contact middle) :
    (data (A) f v.val s contact).base-(A).normalize v.val s ≤ (A).scale.width ∧
      CloseMod (A).scale.stride B.baseVariation ((data (A) f v.val s contact).base-(A).normalize v.val s) := by
  have hB : (A).Bounds := B.matchBounds.bounds
  have hN := hB.normalization v.val s
  have hNrm := B.normalization_room
  have hπ := hB.width_pos (A)
  have hπ' := B.width_value
  have hV := B.baseVariation_nonneg
  have hU := B.normalizationBound_nonneg
  have hMarker := B.markerSpan_nonneg
  have hH := S.margin_pos
  change s-(U).bound ≤ (A).normalize v.val s ∧ (A).normalize v.val s ≤ s at hN
  cases hc : contact with
  | none =>
    rw [data_plain,sub_self]
    exact ⟨hπ.le,⟨0,by simpa only [zero_mul,sub_zero,abs_zero] using hV⟩⟩
  | some t =>
    have hT := hΔ _ (H.displacement t hc)
    obtain ⟨ht₁,ht₂⟩ := abs_le.mp hT
    cases hM : (A).η f t with
    | none =>
      rw [data_unmarked (A) hM]
      change (A).normalize v.val t-(A).normalize v.val s ≤ (A).scale.width ∧
        CloseMod (A).scale.stride B.baseVariation ((A).normalize v.val t-(A).normalize v.val s)
      have hDiff := contact_displacement_bound (A) hB (v := v.val) hT
      change |(A).normalize v.val t-(A).normalize v.val s| ≤ S.margin+(U).bound at hDiff
      have hi := le_abs_self ((A).normalize v.val t-(A).normalize v.val s)
      refine ⟨?_,⟨0,?_⟩⟩
      · rw [hπ']
        omega
      · rw [zero_mul,sub_zero]
        unfold baseVariation
        omega
    | some m =>
      rw [data_marked (A) hM]
      have hBnd := (marked_base_bounds (A) hB (f := f) (h := t) (m := m)).2
      have hAux := H.auxiliary_agrees t m hc hM
      let x := (A).scale.markedBase t m
      let u := (A).normalize v.val x-x
      have hU₀ : -(U).bound ≤ u ∧ u ≤ 0 := by
        have hb := hB.normalization v.val x
        change x-(U).bound ≤ (A).normalize v.val x ∧ _ at hb
        unfold u
        omega
      have hMod := marked_base_rounding (A) (h := t) hAux
      have hDiv : (A).scale.stride ∣ (A).scale.width := by rw [hπ']; exact dvd_mul_left _ _
      have hMod' := hMod.of_dvd hDiv
      have hMBound := abs_le.mp (B.marker_room hM)
      have hMod₀ : (m-t) % (A).scale.modulus * (A).scale.stride ≡ 0 [ZMOD (A).scale.stride] := by
        apply Int.modEq_iff_dvd.mpr
        rw [zero_sub]
        exact dvd_neg.mpr (dvd_mul_left _ _)
      have he : ((A).marked f t m).base-(A).normalize v.val s ≡
          m-t+(t-s)+u-( (A).normalize v.val s-s) [ZMOD (A).scale.stride] := by
        change ((A).marked f t m).base - t ≡
          m-t-(m-t)%(A).scale.modulus*(A).scale.stride+u [ZMOD (A).scale.stride] at hMod'
        have h₁ := hMod'.add_right (t-(A).normalize v.val s)
        have h₂ := (((Int.ModEq.refl (m-t)).sub hMod₀).add_right
          (u+(t-(A).normalize v.val s)))
        have h₂' : m-t-(m-t)%(A).scale.modulus*(A).scale.stride+u+(t-(A).normalize v.val s) ≡
            m-t+(t-s)+u-((A).normalize v.val s-s) [ZMOD (A).scale.stride] := by
          convert h₂ using 1 <;> ring
        convert h₁.trans h₂' using 1
        ring
      change ((A).marked f t m).base-(A).normalize v.val s ≤ (A).scale.width ∧ _
      refine ⟨?_ ,(CloseMod.congr he).mpr ⟨0,?_⟩⟩
      · rw [hπ'] at hBnd ⊢
        omega
      · unfold baseVariation
        rw [zero_mul,sub_zero]
        exact abs_le.mpr ⟨by omega,by omega⟩

omit [Nonempty α] [NeZero g] in
theorem no_small_marker_at_contact {f : ℤ → α} {s t : ℤ}
    (hT : |t-s| ≤ S.margin) (hζ : (A).ζ f s = none) : (A).η f t = none := by
  by_contra hη
  apply EndSearch.nested (A).searches.B_pos (A).searches.S_nonneg (H := S.margin) _ _ hη hζ
  · change (D).spacing+(((D).Be : ℤ)-1)*(D).slope+S.margin ≤ 3*(D).spacing
    have hs := (D).spacing_eq
    have ha : (0 : ℤ) ≤ (D).previous := by positivity
    have hH := S.margin_pos
    have hW := (D).span_nonneg
    have hSlope := (D).slope_pos
    have hB : (0 : ℤ) ≤ ((D).Be : ℤ)*(D).slope := by positivity
    change ((D).spacing : ℤ) = 10*(((D).Be : ℤ)*(D).slope+S.margin+(D).span+(D).previous+1)+1 at hs
    rw [sub_mul,one_mul]
    omega
  · unfold Parameters.center
    rw [show s+(A).lag+(A).searches.offset-(t+(A).lag+(A).searches.offset)=-(t-s) by ring,abs_neg]
    exact hT

omit [Nonempty α] [NeZero g] in
theorem offset_good_clock (v : ShortStream α (D).spacing) (i : Fin S.messageCount)
    {z c : ℤ} (hz : 0 ≤ z) (hz' : z ≤ S.rejectBound α+S.compensationLimit)
    (hc : c = 0 ∨ c = S.clockCorrection i) :
    (A).clock (z+B.offsets v.template i+c-(A).lag) ∉ (A).badClock := by
  have hzNat : z.toNat ≤ S.rejectBound α+S.compensationLimit := by omega
  obtain ⟨a,ha⟩ : ∃ a : Bool, c = if a then S.clockCorrection i else 0 := by
    rcases hc with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have he := deep_mem_clockList B.clocks.time S.clockCorrection i a hzNat
  have hMem := Finset.mem_union_right (earlyClockList S.positions (S.rejectBound α+S.compensationLimit)) he
  have hClock := B.clocks.final.avoided _ hMem
  have hC := B.clocks.clock_eq_of_modEq (B.offset_actual v.template i).1
  change B.clocks.final.clock (z+B.offsets v.template i+c-B.clocks.lag) ∉ B.clocks.spec.W
  rw [map_sub,B.clocks.clock_lag,sub_zero,ha]
  unfold positionVariant at hClock
  rw [Int.toNat_of_nonneg hz] at hClock
  rw [show z+B.offsets v.template i+(if a then S.clockCorrection i else 0) =
    B.offsets v.template i+(if a then S.clockCorrection i else 0)+z by ring]
  simpa only [map_add,hC] using hClock

omit [Nonempty α] [NeZero g] in
theorem offset_rotation_clock (v u : ShortStream α (D).spacing) (i : Fin S.messageCount)
    {t q c : ℤ} (hv : B.phases.Legal v.val t) (hu : B.phases.Legal u.val t)
    (hc : c = 0 ∨ c = S.clockCorrection i)
    (hQ : MarkerSearch.FirstAfter {x | v.val x ≠ u.val x} t q) :
    (A).clock (q-t+(A).adjustment v.val u.val+B.offsets v.template i+c-(A).lag) ∉ (A).badClock := by
  have h := (B.adjust_safe _ _ _ (B.phases.disagreement_of_legal hv hu hQ)).2 i
  have he := B.clocks.clock_eq_of_modEq (B.offset_actual v.template i).1
  change B.clocks.final.clock (q-t+TemplatePhases.adjustmentFn B.adjust v.val u.val+B.offsets v.template i+
    c-B.clocks.lag) ∉ B.clocks.spec.W
  rw [map_sub,B.clocks.clock_lag,sub_zero]
  unfold TemplatePhases.adjustmentFn
  rw [dite_eq_left v.property,dite_eq_left u.property]
  rcases hc with hC|hC
  · rw [hC,add_zero,show q-t+B.adjust v.template u.template+B.offsets v.template i =
      q-t+(B.offsets v.template i+B.adjust v.template u.template) by ring]
    simpa only [map_add,he] using h.1
  · rw [hC,show q-t+B.adjust v.template u.template+B.offsets v.template i+S.clockCorrection i =
      q-t+(B.offsets v.template i+S.clockCorrection i+B.adjust v.template u.template) by ring]
    simpa only [map_add,he] using h.2

set_option maxHeartbeats 1000000 in
noncomputable def vetoPlan (hE : 0 ≤ E)
    {f : ℤ → α} (v : ShortStream α (D).spacing) {s I : ℤ} {Δ : Set ℤ} {contact : Option ℤ}
    {middle : Bool} (i : Fin S.messageCount) (hi : i ∈ S.indices)
    (hΔ : ∀ x ∈ Δ, |x| ≤ S.margin)
    (H : Sender (A) f v.val B.phases.Legal Δ I s (B.offsets v.template i) contact middle)
    (hClk : (data (A) f v.val s contact).clockCorrection = S.clockCorrection i)
    (hShift : (data (A) f v.val s contact).roundShift = (B.referenceFields).roundShift i)
    (hRes : (data (A) f v.val s contact).roundResidue = (B.referenceFields).roundResidue i) :
    VetoPlan (A) f v.val s (B.offsets v.template i) contact S.indices B.referenceFields i
      (S.rejectBound α) B.trackingTolerance := by
  have hπ : 0 < π := by have := B.ell_pos; positivity
  have hN := B.restart_large
  have hBnd : (A).Bounds := B.matchBounds.bounds
  have hTop := B.receiver_test_room hE
  have hI := S.earlyEnd_nonneg
  have hGeo := B.contact_base_geometry v hΔ H
  refine {
    rough := B.roughTolerance
    markerSpan := B.markerSpan
    adjustmentMax := S.compensationLimit
    clockPeriod := B.clocks.final.period
    baseVariation := B.baseVariation
    index := hi
    size := by
      change 100*(S.rejectBound α : ℤ) ≤ 66*B.restart
      have hTest : (S.rejectBound α : ℤ) ≤ (D).adjustLength := by exact_mod_cast B.test_le_adjust
      have hAdjust := B.adjust_room
      have := S.margin_pos
      omega
    window := (B.offset_actual v.template i).2.2.2.2
    widths := by rw [B.width_value]; change 2100*π ≤ 4*B.restart; omega
    anchor := ?_
    clock := ?_
    separates := fun h => (B.offset_origin_separated v.template i).2 (h.mono (by
      have hR := B.rough_width hE
      have hr := le_max_left (S.rejectBound α : ℤ) ((D).adjustLength : ℤ)
      omega))
    clock_kernel := B.clocks.final.periodic
    norm_clock := normalization_clock_dvd (U) v.val
    norm_modulus := (U).normalize_dvd v.val
    block_width := B.deep_width_dvd
    width_stride := by rw [B.width_value]; change (B.ell : ℤ) ∣ π; exact dvd_mul_left _ _
    stride_modulus := by change (B.ell : ℤ) ≡ 1 [ZMOD ((2^r : ℕ) : ℤ)]; push_cast; exact B.ell_modulus
    base_upper := hGeo.1
    base_rough := hGeo.2
    rough_room := le_rfl
    base_nonnegative := B.baseVariation_nonneg
    missing := fun hζ h hc => B.no_small_marker_at_contact (hΔ _ (H.displacement h hc)) hζ
    fine_room := B.fine_width
    marker_nonnegative := B.markerSpan_nonneg
    marker_room := fun h m _ hm => B.marker_room hm
    clock_field := hClk
    shift_field := hShift
    residue_field := hRes
    clock_offset := B.offsets_same_clock _ _ _ }
  · intro q
    have hp := B.adjustment_bound f v.val q
    exact ⟨by rw [abs_of_nonneg hp.1]; exact hp.2,by omega⟩
  · intro z hz hz' c hc
    exact B.offset_good_clock v i hz hz' (by rwa [hClk] at hc)


set_option maxHeartbeats 1200000 in
theorem matchPlan (hE : 0 ≤ E)
    {f : ℤ → α} (v : ShortStream α (D).spacing) {s k I : ℤ} {Δ : Set ℤ}
    {contact : Option ℤ} {middle : Bool} (i : Fin S.messageCount) (hi : i ∈ S.indices)
    (hΔ : ∀ x ∈ Δ, |x| ≤ S.margin)
    (H : Sender (A) f v.val B.phases.Legal Δ I s (B.offsets v.template i) contact middle)
    (hk : k = (data (A) f v.val s contact).base+B.offsets v.template i)
    (hClk : (data (A) f v.val s contact).clockCorrection = S.clockCorrection i)
    (hShift : (data (A) f v.val s contact).roundShift = (B.referenceFields).roundShift i)
    (hRes : (data (A) f v.val s contact).roundResidue = (B.referenceFields).roundResidue i) :
    MatchPlan (A) f v.val s k (B.offsets v.template i) B.trackingDistance
      (data (A) f v.val s contact).base B.phases.Legal := by
  let V := B.vetoPlan hE v i hi hΔ H hClk hShift hRes
  let base := (data (A) f v.val s contact).base
  let offset := B.offsets v.template i
  have hB : (A).Bounds := B.matchBounds.bounds
  have hN := B.restart_large
  have hπ : 0 < π := by have := B.ell_pos; positivity
  have hR := B.frontHead_le_stride hE
  have hW := B.stride_le_width
  have hLow : s-5*π ≤ base := by
    have h := (sender_base_range hB H).1
    rwa [B.width_value] at h
  have hC := B.center_offset_bounds.2
  have hOff : 28*B.restart < 100*offset := (B.offset_actual v.template i).2.2.2.1
  have hAdjust := B.adjust_room
  have hMargin := S.margin_pos
  have hCenter : (A).center s = s+B.clocks.lag+(D).offset α := rfl
  have hBaseNorm : (U).normalize v.val base = base := B.data_normalized H
  have hRest : (A).scale.restartLength = B.restart := rfl
  change k = base+offset at hk
  refine V.match_plan hB H hk (by rw [hCenter]; omega) (by rw [hCenter]; omega)
    (by unfold trackingDistance; omega) (by change 100*((D).adjustLength : ℤ) ≤ 66*B.restart; omega) ?_ ?_ ?_ ?_
  · intro h
    exact (B.offset_origin_separated v.template i).2 (h.mono (by
      rw [show V.rough = B.roughTolerance from rfl]
      change B.roughTolerance+(D).adjustLength ≤ B.clocks.separationRadius B.phases E
      have hR := B.rough_width hE
      have hmax := le_max_right (S.rejectBound α : ℤ) ((D).adjustLength : ℤ)
      omega))
  · intro n hn hg
    let t := base+(n:ℤ)*B.restart
    change AgreesOn f v.val ((A).center s) (t+B.trackingDistance) at hg
    change StandardHead (A) f v.val t
    have hN₀ : 0 < B.restart := B.restart_positive
    have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
    have hMul : B.restart ≤ (n:ℤ)*B.restart := le_mul_of_one_le_left hN₀.le hn'
    have hStd : (U).normalize v.val t = t :=
      DeepNormalization.standard_at_turns (U) (B.periodic_restart v) hBaseNorm n
    have hStd' := B.phases.standard_normalize (U) rfl (fun _ => HEq.rfl) v t
    rw [hStd] at hStd'
    apply B.full_from_phase v hStd' hStd
    intro x hx hx'
    exact hg x (by rw [hCenter]; dsimp [t] at hx; omega)
      (by unfold trackingDistance; omega)
  · intro n
    have he := B.template_period_dvd_restart v.template
    have hDiv : (v.template.period : ℤ) ∣ (n:ℤ)*(A).scale.restartLength := by
      rw [hRest]
      exact he.trans (dvd_mul_left _ _)
    have hPhase := (B.phases.legal_add_period v k ((n:ℤ)*(A).scale.restartLength) hDiv).mpr
      (show B.phases.Legal v.val k from hk.symm ▸ H.legal_cut)
    exact hPhase
  · intro t u q c hu huL hvL hc hq
    exact B.offset_rotation_clock v ⟨u,hu⟩ i hvL huL (by rwa [hClk] at hc) hq

end StarHeight.Params.EarlyScales.Concrete
