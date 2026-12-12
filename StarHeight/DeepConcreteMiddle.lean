module

public import StarHeight.DeepRequired
public import StarHeight.ParamsConcreteFront
public import StarHeight.ParamsDecodeShift

@[expose] public section

namespace StarHeight.Params.EarlyScales.Concrete

open OAI.GeneralizedStarHeight LocalMarkers RightRegular
open StarHeight.EpisodeTerminal StarHeight.DeepHead StarHeight.EarlyPlan StarHeight.EarlyState
open scoped Classical

variable {α M : Type*} [Fintype α] [Nonempty α] [Monoid M] [Fintype M]
  {g K r k : ℕ} [NeZero g]
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j} {ε : Fin k → ℤ}
  {T : FreeMonoid α →* M} {E : ℤ} (B : Concrete S ε T E)

local notation "P" => B.clocks.placement
local notation "A" => B.parameters
local notation "D" => B.clocks.terminalSizes
local notation "π" => ((2:ℤ)^r*B.ell)
local notation "U" => B.clocks.normalization B.phases E

omit [Nonempty α] [NeZero g] in
/-- A middle sender's near phase keeps every neighboring head eligible
for the pure head test. In particular the sending origin has no contact. -/
theorem middle_head_good (hIndex : ∀ a, j a = a.2.1.j)
    (β : Shift M (Space M) (ZMod 2) g) (F : (ℤ → α) → ℤ → Frame M) (σ : List α → V M)
    (hE : 0 ≤ E) {f : ℤ → α} {s : ℤ}
    (hm : (B.program hIndex β F σ).middle f s) :
    ¬ (A).headFault f s ∧ (B.program hIndex β F σ).contactOrigin f s = none := by
  let Q := B.program hIndex β F σ
  have hI : Q.I = S.earlyEnd := by
    unfold Program.I
    change B.recordLayout.boundary (Fin.last g) = S.earlyEnd
    rw [B.recordLayout_boundary]
    rfl
  obtain ⟨_,_,v,q,hSeed,_,hRange,⟨δ,hδ,hNormal⟩,hPure⟩ := hm
  obtain ⟨a,ha,b,hb,rfl⟩ := hδ
  have ha' : a ∈ S.positions := ha
  have hb' : b ∈ S.positions := hb
  let w : ShortStream α (D).spacing := ⟨v, ((A).seed_spec.mp hSeed).1⟩
  have hStandard : B.phases.Standard w.val (s-(a-b)) := by
    have hEq : (U).normalize w.val (s-(a-b)) = s-(a-b) := hNormal
    exact (B.phases.standard_iff_stream w _).mpr (((U).normalize_eq_self_iff w _).mp hEq)
  have hNorm := (U).normalize_bounds v s
  have hU := B.normalization_room
  have hPi := B.stride_le_width
  have hLong := B.restart_large
  have hHead := B.frontHead_le_stride hE
  have hLag := B.clocks.lag_larger
  have hM := S.margin_pos
  have hP := B.head_ge
  change 65*B.restart ≤ 100*(q-(U).normalize v s) at hRange
  have hCover : s + B.frontHead ≤ q := by omega
  have hA : AgreesOn f w.val (s+S.earlyEnd) (s+B.frontHead) := by
    rw [hI] at hPure
    exact fun z hz hz' => hPure z hz (hz'.trans_le hCover)
  have hPureHead := head_start_from_pure B.scheme (B.terminalBase) w.property hA
    (P).lastOffset_nonneg
    (fun t ht a' ha' => by
      apply (D).displaced_search_visible (U) rfl B.clocks.lag B.ell B.restart
        B.clocks.final.clock B.clocks.spec.W (P).localFault (TemplatePhases.adjustmentFn B.adjust)
      · change s+S.earlyEnd ≤ s+B.clocks.lag+(P).lastOffset
        have := B.clocks.early_le_lag
        have := (P).lastOffset_nonneg
        omega
      · unfold frontHead
        omega
      · change |t-s| ≤ S.margin at ht
        change |t-s| ≤ 2*S.margin
        exact ht.trans (by omega)
      · exact ha')
    (fun t ht => by
      have ht' : |t-s| ≤ S.margin := by
        rcases ht with rfl|⟨c,hc,d,hd,rfl⟩
        · simpa only [sub_self,abs_zero] using hM.le
        · rw [show s+c-d-s=c-d by ring]
          exact S.positions_diameter hc hd
      obtain ⟨hlo,hhi⟩ := abs_le.mp ht'
      have hLeft : s+S.earlyEnd ≤ t+B.clocks.lag := by omega
      have hRight : t+B.clocks.lag+(P).lastOffset ≤ s+B.frontHead := by
        have hEx : S.margin+(P).lastOffset ≤ (D).head α := by
          unfold TerminalSizes.head TerminalSizes.offset
          have := (D).width_nonneg
          have := (D).span_nonneg
          have := (D).H_nonneg
          have hR := (Int.natCast_nonneg _).trans ((D).rule α).radius_ge
          have hAux : 0 ≤ (D).auxiliary := by unfold TerminalSizes.auxiliary; omega
          have hAdj : (0 : ℤ) ≤ (D).adjustLength := by positivity
          have hK : (0 : ℤ) ≤ (D).seedLength := by positivity
          have hDH : (D).H = S.margin := rfl
          have hDO : (D).outerHead = (P).lastOffset := rfl
          omega
        unfold frontHead
        omega
      change ¬ (P).localFault f (t+B.clocks.lag)
      rw [((P).localFault_congr hLeft hRight hA), B.localFault_at_phase w t]
      by_cases hPeriod : w.template.period < S.periodFloor
      · obtain ⟨l,hl,hd,hp⟩ := (shortPeriod_iff_template w).mpr hPeriod
        exact (P).localFault_absent_of_short ⟨l,hl,hd.trans_le B.floor_le_ordinary,hp⟩ t
      · have hLarge := le_of_not_gt hPeriod
        rcases ht with rfl|⟨c,hc,d,hd,rfl⟩
        · have hx := (P).localFault_clear_of_standard B.phases S.positions B.legal_faults w hLarge
            hStandard ha' hb' ha' ha'
          convert hx using 3
          ring
        · have hx := (P).localFault_clear_of_standard B.phases S.positions B.legal_faults w hLarge
            hStandard ha' hb' hc hd
          convert hx using 3
          ring)
  refine ⟨hPureHead.head,?_⟩
  cases hc : Q.contactOrigin f s with
  | none => rfl
  | some t =>
    have hh := (Q.contactOrigin_spec hc).2.2
    have hNone := hPureHead.no_contact
    change (A).contactBase f s = _ at hh
    change (A).contactBase f s = none at hNone
    rw [hNone] at hh
    cases hh


omit [Nonempty α] [NeZero g] in
/-- A surviving provisional slot on a small continuation forces the
sending base to be the actual origin during a full overrun. -/
theorem small_base_of_surviving_slot (hIndex : ∀ a, j a = a.2.1.j)
    (β : Shift M (Space M) (ZMod 2) g) (F : (ℤ → α) → ℤ → Frame M) (σ : List α → V M)
    (hE : 0 ≤ E) {f : ℤ → α} (v : ShortStream α (D).spacing) {s k₀ : ℤ}
    (hSmall : DeepCross.ShortPeriod S.periodFloor v.val)
    (hRoom : s+S.earlyEnd+B.trackingDistance ≤ k₀)
    (hSlots : (B.program hIndex β F σ).deepSlots f v.val s k₀ ≠ ∅) :
    (B.program hIndex β F σ).pivot f v.val s = s := by
  let Q := B.program hIndex β F σ
  obtain ⟨i,hi⟩ := Set.nonempty_iff_ne_empty.mpr hSlots
  have hOld : AgreesOn f v.val (s+Q.layout.position i) k₀ := by
    simpa only [Program.deepSlots, ite_eq_left hSmall, Set.mem_ofPred_eq] using hi
  have hp : Q.layout.position i ∈ S.positions := by
    rw [Q.placed i]
    exact Q.S.mem i
  obtain ⟨hP₀,hP₁⟩ := S.position_room hp
  have hRange : Q.layout.position i ≤ S.earlyEnd := by omega
  have hTail : AgreesOn f v.val (s+Q.layout.position i) (s+Q.layout.position i+B.trackingDistance) := by
    exact fun z hz hz' => hOld z hz (by omega)
  have hPeriod := (shortPeriod_iff_template v).mp hSmall
  have hV := B.small v.template hPeriod
  have hStd (z : ℤ) : B.phases.Standard v.val z :=
    (B.phases.standard_iff_stream v z).mpr (.inl hV.2)
  have hLegal : B.phases.Legal v.val (s+Q.layout.position i) := by
    have hh := (B.phases.standard_iff_legal v (s+Q.layout.position i)).mp (hStd _)
    rwa [hV.1,add_zero] at hh
  have hStart := B.start_from_phase v hp hLegal hE hTail
  have hC : Q.contactOrigin f s = none := by
    cases hc : Q.contactOrigin f s with
    | none => rfl
    | some t =>
      have hpivot := (Q.contactOrigin_spec hc).2.2
      have he := hStart.no_contact
      change (A).contactBase f s = none at he
      change (A).contactBase f s = some _ at hpivot
      rw [he] at hpivot
      cases hpivot
  have hNorm : (A).normalize v.val s = s :=
    ((U).normalize_eq_self_iff v s).mpr (.inl hV.2)
  change (data (A) f v.val s (Q.contactOrigin f s)).base = s
  rw [hC,data_plain]
  exact hNorm

end StarHeight.Params.EarlyScales.Concrete
