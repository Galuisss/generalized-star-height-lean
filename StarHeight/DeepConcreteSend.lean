module

public import StarHeight.DeepConcretePack
public import StarHeight.DeepRequired

@[expose] public section

namespace StarHeight.Params.EarlyScales.Concrete

open OAI.GeneralizedStarHeight LocalMarkers RightRegular
open StarHeight.EpisodeOuter StarHeight.EpisodeTerminal StarHeight.DeepHead
open StarHeight.EarlyPlan StarHeight.EarlyState
open scoped Classical

variable {α M : Type*} [Fintype α] [Nonempty α] [Monoid M] [Fintype M]
  {g K r : ℕ} [NeZero g]
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j}
  {T : FreeMonoid α →* M} {E : ℤ} (B : Concrete S S.clockCorrection T E)

local notation "D" => B.clocks.terminalSizes
local notation "U" => B.clocks.normalization B.phases E

omit [Nonempty α] [NeZero g] in
theorem data_normalized_of_auxiliary {f : ℤ → α} (v : ShortStream α (D).spacing)
    {s : ℤ} {contact : Option ℤ}
    (hAux : ∀ t m, contact = some t → B.parameters.η f t = some m →
      B.parameters.adjustmentSeed f (m+B.parameters.auxiliary) = some v.val) :
    (U).normalize v.val (data B.parameters f v.val s contact).base =
      (data B.parameters f v.val s contact).base := by
  cases hc : contact with
  | none => exact DeepNormalization.normalize_idempotent (U) v.val s
  | some t =>
    cases ht : B.parameters.η f t with
    | none =>
      rw [data_unmarked B.parameters ht]
      exact DeepNormalization.normalize_idempotent (U) v.val t
    | some m =>
      rw [data_marked B.parameters ht, marked_base_eq_of_auxiliary B.parameters (hAux t m hc ht)]
      exact DeepNormalization.normalize_idempotent (U) v.val (B.parameters.scale.markedBase t m)

omit [Nonempty α] [NeZero g] in
private theorem period_dvd_between_offsets (v : ShortStream α (D).spacing)
    (i i' : Fin S.messageCount) :
    ((v.template.period*(Fintype.card M).factorial : ℕ) : ℤ) ∣
      B.offsets v.template i' - B.offsets v.template i := by
  have H := ((B.offset_actual v.template i).2.2.1).trans ((B.offset_actual v.template i').2.2.1).symm
  have hDiv : ((v.template.period*(Fintype.card M).factorial : ℕ) : ℤ) ∣
      (S.outerMod.lcm (v.template.period*(Fintype.card M).factorial) : ℕ) := by
    exact_mod_cast Nat.dvd_lcm_right _ _
  exact Int.modEq_iff_dvd.mp (H.of_dvd hDiv)

set_option maxHeartbeats 1400000 in
omit [Nonempty α] in
/-- Every active copy of the message for a required deep sender supports
the same state, extended products, record and finite selection fields. -/
theorem candidate_sends (hIndex : ∀ a, j a = a.2.1.j)
    (β : Shift M (Space M) (ZMod 2) g)
    (F : (ℤ → α) → ℤ → Frame M) (σ : List α → V M)
    (βₒ : (Fin g → Entry M) → V M)
    {f : ℤ → α} (v : ShortStream α (D).spacing) {s z last : ℤ}
    (a : Space M × Memory M g K r) (middle : Bool) (i₀ : Fin S.messageCount)
    (hLeft : s ≤ z ∧ z ≤ (B.parameters).center s) (hPure : AgreesOn f v.val z last) :
    let Q := B.program hIndex β F σ
    let S₀ := B.tests hIndex β F σ βₒ
    let c := Q.contactOrigin f s
    let base := (data Q.E f v.val s c).base
    let cut := fun i => base + B.offsets v.template i
    ∀ (_hHead : ¬ Q.E.headFault f s) (_hNo : Q.E.η f s = none)
      (_hSeed : Q.E.seed f (Q.E.center s) = some v.val)
      (_hAux : ∀ t m, c = some t → Q.E.η f t = some m → Q.E.adjustmentSeed f (m+Q.E.auxiliary) = some v.val)
      (_hMid : middle = true → c = none ∧ Near Q.E v.val Q.Δ s ∧ AgreesOn f v.val (s+Q.I) last)
      (_hCovers : ∀ i, cut i ≤ last)
      (_hWindows : ∀ i, ((D).spacing : ℤ)^2 ≤ cut i-z ∧
        s+Q.I ≤ cut i-Fintype.card M*(v.template.period : ℤ) ∧
        z ≤ cut i-Fintype.card M*(v.template.period : ℤ)),
      ∃ m : S.Address, |m.delta| ≤ S.margin ∧ m.middle = middle ∧
        (∀ i, S.messageCode i = m → S₀.SendAt f v.val s (cut i) a i) := by
  intro Q S₀ c base cut hHead hNo hSeed hAux hMid hCovers hWindows
  let mail := B.mail hIndex β F σ βₒ
  have hNormal := B.data_normalized_of_auxiliary v (s := s) hAux
  change (U).normalize v.val base = base at hNormal
  have hLegal (i : Fin S.messageCount) : S₀.legal v.val (cut i) := by
    change B.phases.Legal v.val (base+B.offsets v.template i)
    rw [← hNormal]
    exact B.offset_from_normalized v base i
  have hSender (i : Fin S.messageCount) :
      Sender Q.E f v.val S₀.legal Q.Δ Q.I s (B.offsets v.template i) c middle :=
    Q.sender_of_actual_head hHead hNo hSeed hAux
      (fun x hx hx' => hPure x (hLeft.2.trans hx) (hx'.trans_le (hCovers i))) (hLegal i)
      (fun hm => ⟨(hMid hm).1,(hMid hm).2.1,
        fun x hx hx' => (hMid hm).2.2 x hx (hx'.trans_le (hCovers i))⟩)
  obtain ⟨m,hm,hMid',hDispatch,hMatch⟩ := B.packet_at_concrete_cut hIndex β F σ βₒ f v s (cut i₀) middle a
  have hPer : Function.Periodic v.val (v.template.period : ℤ) := by
    rw [← v.phase_spec]
    exact (periodic_shiftStream v.phase _).mpr v.template.representative.periodic
  have hRec (i₁ i₂ : Fin S.messageCount) (hOrd : cut i₁ ≤ cut i₂) :
      Q.deepRecord f v.val s (cut i₁) a.2 = Q.deepRecord f v.val s (cut i₂) a.2 := by
    have hGap : (v.template.period*(Fintype.card M).factorial) ∣ (cut i₂-cut i₁).toNat := by
      apply Int.natCast_dvd_natCast.mp
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr hOrd)]
      have he : cut i₂-cut i₁ = B.offsets v.template i₂ - B.offsets v.template i₁ := by
        dsimp only [cut]
        ring
      rw [he]
      exact B.period_dvd_between_offsets v i₁ i₂
    exact Q.deepRecord_copies B.floor_le_terminal v.property hPer hLeft.1
      (hWindows i₁).1 hOrd hGap (hWindows i₁).2.1 (hWindows i₁).2.2
      (fun x hx hx' => hPure x hx (hx'.trans_le (hCovers i₂))) a.2
  refine ⟨m,hm,hMid',?_⟩
  intro i hi
  have ⟨hActive,hFields⟩ := hMatch i hi
  have hRec' : Q.deepRecord f v.val s (cut i₀) a.2 = Q.deepRecord f v.val s (cut i) a.2 :=
    (le_total (cut i₀) (cut i)).elim (hRec i₀ i) (fun h => (hRec i i₀ h).symm)
  have hCopy : mail.encode f v.val s (cut i₀) = mail.encode f v.val s (cut i) := by
    change Q.encodeAdvanced (h := S.messageRadius) (U) f v.val s (cut i₀) =
      Q.encodeAdvanced (h := S.messageRadius) (U) f v.val s (cut i)
    apply Q.encodeAdvanced_copy (U) f v.val
    intro t ht ht'
    have hZ (l) : z ≤ cut l := by have := (hWindows l).1; have := sq_nonneg ((D).spacing : ℤ); omega
    exact hPure t ((le_min (hZ i₀) (hZ i)).trans ht) (ht'.trans_le (max_le (hCovers i₀) (hCovers i)))
  have hSend := Q.dispatch_at_copy mail hDispatch hCopy hRec'
  have hOff := B.streamFields_offset v i
  refine ⟨hActive,?_,hFields,?_,?_⟩
  · change cut i = base + (B.streamFields v.val).offset i
    rw [hOff]
  · change Sender Q.E f v.val S₀.legal Q.Δ Q.I s
      ((B.streamFields v.val).offset i) c ((B.streamFields v.val).middle i)
    have hMid'' : (B.streamFields v.val).middle i = middle := by
      rw [B.streamFields_of_short v]
      exact (congrArg Message.middle hi).trans hMid'
    rw [hOff,hMid'']
    exact hSender i
  · change Q.dispatch mail (S.messageCode i) f v.val s (Q.pivot f v.val s+(B.streamFields v.val).offset i) a
    rw [hi,hOff]
    exact hSend

end StarHeight.Params.EarlyScales.Concrete
