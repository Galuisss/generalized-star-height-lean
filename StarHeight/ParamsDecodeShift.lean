module

public import StarHeight.ParamsMessage
public import StarHeight.AdvancedNormalization

/-! Reconstruct the relative normalization from the finite phase class and wrap bit. -/

@[expose] public section

open OAI.GeneralizedStarHeight
open StarHeight.EarlyPlan StarHeight.EarlyPlan.Program StarHeight.DeepNormalization
open scoped Classical

namespace StarHeight.Params.EarlyScales.Concrete

variable {α M : Type*} [Fintype α] [Monoid M] [Fintype M] {g K r : ℕ}
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j}
  {T : FreeMonoid α →* M} {E : ℤ} (B : Concrete S S.clockCorrection T E)

local notation "D" => B.clocks.terminalSizes
local notation "U" => (B.clocks.normalization B.phases E)

noncomputable def phaseClass (v : ShortStream α (D).spacing) (s : ℤ) : Fin (2^r) :=
  let g := v.template.period.gcd (2^r)
  let z := (v.phase+s)%(g:ℤ)
  ⟨z.toNat,by
    have hBe : 0 < (2:ℕ)^r := by positivity
    have hg := Nat.gcd_pos_of_pos_left (2^r : ℕ) v.template.period_pos
    have hgz : (0 : ℤ) < g := by exact_mod_cast hg
    have hz₀ : 0 ≤ z := Int.emod_nonneg _ hgz.ne'
    have hz₁ : z < (g : ℤ) := Int.emod_lt_of_pos _ hgz
    have hgg : g ≤ 2^r := Nat.gcd_le_right _ hBe
    exact ((Int.toNat_lt hz₀).mpr hz₁).trans_le hgg⟩

theorem phaseClass_val (v : ShortStream α (D).spacing) (s : ℤ) :
    ((B.phaseClass v s).val : ℤ) = (v.phase+s) % (v.template.period.gcd (2^r) : ℤ) := by
  apply Int.toNat_of_nonneg
  exact Int.emod_nonneg _ (by exact_mod_cast (Nat.gcd_pos_of_pos_left (2^r : ℕ) v.template.period_pos).ne')

theorem phaseClass_translate (v : ShortStream α (D).spacing) (s t : ℤ) :
    B.phaseClass (v.shift t) (s-t) = B.phaseClass v s := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [B.phaseClass_val,B.phaseClass_val,ShortStream.template_shift]
  have hd : (v.template.period.gcd (2^r) : ℤ) ∣ (v.template.period : ℤ) := by
    exact_mod_cast Nat.gcd_dvd_left v.template.period (2^r)
  have h := ((v.phase_shift t).of_dvd hd).add_right (s-t)
  rw [show v.phase+t+(s-t)=v.phase+s by ring] at h
  exact h

theorem phaseClass_normalize (v : ShortStream α (D).spacing) (s : ℤ) :
    B.phaseClass v ((U).normalize v.val s) = B.phaseClass v s := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [B.phaseClass_val,B.phaseClass_val]
  have hd : (v.template.period.gcd (2^r) : ℤ) ∣ (2^r : ℕ) := by
    exact_mod_cast Nat.gcd_dvd_right v.template.period (2^r)
  have h := hd.trans ((U).normalize_dvd v.val s)
  apply Int.modEq_iff_dvd.mpr
  rw [show v.phase+s-(v.phase+(U).normalize v.val s) = -((U).normalize v.val s-s) by ring]
  exact dvd_neg.mpr h

noncomputable def templateMessageShift (m : S.Address) (c : Template α (D).spacing) : ℤ :=
  if m.row = .unmarked then
    let W := (U).phase c
    let a := (m.phaseClass.val : ℤ)
    let p := (((U).periodMod*(U).endpointMod).lcm c.period : ℕ)
    let e := Normalization.relativeResidue ((U).periodMod*(U).endpointMod) c.period
      (W.choose a-W.choose (a-m.delta)-m.delta)
    m.delta+decodeDifference p (U).lead e m.wrapped m.standard (m.head.row m.delta).standard
  else 0

noncomputable def messageShift (m : S.Address) (v : ℤ → α) : ℤ :=
  if h : DeepCross.ShortPeriod (D).spacing v then B.templateMessageShift m (ShortStream.template ⟨v,h⟩)
  else 0

theorem messageShift_translate (m : S.Address) (v : ℤ → α) (t : ℤ) :
    B.messageShift m (shiftStream v t) = B.messageShift m v := by
  by_cases h : DeepCross.ShortPeriod (D).spacing v
  · let w : ShortStream α (D).spacing := ⟨v,h⟩
    change B.messageShift m (w.shift t).val = B.messageShift m w.val
    simp only [messageShift,dite_eq_left w.property,dite_eq_left (w.shift t).property]
    change B.templateMessageShift m (w.shift t).template = B.templateMessageShift m w.template
    rw [ShortStream.template_shift]
  · simp only [messageShift,dite_eq_right h,dite_eq_right (mt (shortPeriod_shiftStream v t).mp h)]

private theorem provisional_difference_from_class (v : ShortStream α (D).spacing) (s t : ℤ) :
    let W := (U).phase v.template
    let a := ((B.phaseClass v t).val : ℤ)
    let p := (((U).periodMod*(U).endpointMod).lcm v.template.period : ℕ)
    Normalization.relativeResidue ((U).periodMod*(U).endpointMod) v.template.period
      (W.choose a-W.choose (a-(t-s))-(t-s)) =
    ((U).provisional v t-(U).provisional v s)%(p:ℤ) := by
  dsimp only
  let W := (U).phase v.template
  let a := ((B.phaseClass v t).val : ℤ)
  have hG : (U).endpointMod = 2^r := rfl
  have ha : a ≡ v.phase+t [ZMOD (v.template.period.gcd (U).endpointMod : ℤ)] := by
    dsimp [a]
    rw [B.phaseClass_val,hG]
    exact Int.emod_emod _ _
  have ht := W.stable ha
  have he := ha.sub_right (t-s)
  rw [show v.phase+t-(t-s) = v.phase+s by ring] at he
  have hs := W.stable he
  have hX := (U).provisional_spec v s
  have hY := (U).provisional_spec v t
  apply Normalization.relativeResidue_eq _ _ _ _ (Nat.mul_pos (U).periodMod_pos (U).endpointMod_pos)
    v.template.period_pos (dvd_sub hY.2.2.1 hX.2.2.1)
  change (U).provisional v t-(U).provisional v s ≡ W.choose a-W.choose (a-(t-s))-(t-s)
    [ZMOD (v.template.period : ℤ)]
  rw [ht,hs]
  have hp := (hY.2.2.2.sub hX.2.2.2).sub_right (t-s)
  convert hp using 1
  ring

theorem messageShift_correct (v : ShortStream α (D).spacing) (s t : ℤ) (m : S.Address)
    (hrow : m.row = .unmarked) (hδ : m.delta=t-s) (hclass : m.phaseClass=B.phaseClass v t)
    (hs : m.standard = decide ((U).normalize v.val s = s))
    (ht : (m.head.row m.delta).standard = decide ((U).normalize v.val t = t))
    (hw : m.wrapped = decide ((U).provisional v t < (U).provisional v s)) :
    B.messageShift m v.val = (U).normalize v.val t-(U).normalize v.val s := by
  let W := (U).phase v.template
  let p := (((U).periodMod*(U).endpointMod).lcm v.template.period : ℕ)
  let x := (U).provisional v s
  let y := (U).provisional v t
  have hp : (0 : ℤ) < p := by
    exact_mod_cast Nat.lcm_pos (Nat.mul_pos (U).periodMod_pos (U).endpointMod_pos) v.template.period_pos
  have hX := (U).provisional_spec v s
  have hY := (U).provisional_spec v t
  change -(U).lead-(p:ℤ) < x ∧ x ≤ -(U).lead ∧ _ at hX
  change -(U).lead-(p:ℤ) < y ∧ y ≤ -(U).lead ∧ _ at hY
  have hδ' := B.provisional_difference_from_class v s t
  change Normalization.relativeResidue ((U).periodMod*(U).endpointMod) v.template.period
    (W.choose ((B.phaseClass v t).val : ℤ)-W.choose ((B.phaseClass v t).val-(t-s))-(t-s)) =
    (y-x)%(p:ℤ) at hδ'
  have hS := (U).normalize_eq_self_iff v s
  have hT := (U).normalize_eq_self_iff v t
  unfold messageShift templateMessageShift
  rw [dite_eq_left v.property,ite_eq_left hrow,ht,hδ,hclass,hw,hs]
  change t-s+decodeDifference p (U).lead _ (decide (y<x))
      (decide ((U).normalize v.val s=s)) (decide ((U).normalize v.val t=t)) =
    (U).normalize v.val t-(U).normalize v.val s
  by_cases ha : W.all = true
  · have he : (U).normalize v.val s=s := hS.mpr (Or.inl ha)
    have he' : (U).normalize v.val t=t := hT.mpr (Or.inl ha)
    simp [he,he',decodeDifference]
  · have ha' : W.all = false := Bool.eq_false_iff.mpr ha
    have hP₁ (h : decide ((U).normalize v.val s=s) = true) : (p : ℤ) ∣ x := by
      have hS' := hS.mp (of_decide_eq_true h)
      exact Int.ofNat_dvd_left.mpr ((U).provisional_standard_dvd v s ha' hS')
    have hP₂ (h : decide ((U).normalize v.val t=t) = true) : (p : ℤ) ∣ y := by
      have hT' := hT.mp (of_decide_eq_true h)
      exact Int.ofNat_dvd_left.mpr ((U).provisional_standard_dvd v t ha' hT')
    rw [decodeDifference_spec hp hX.1 hX.2.1 hY.1 hY.2.1 hδ' hP₁ hP₂]
    have hs' := (U).normalize_eq_provisional v s
    have ht' := (U).normalize_eq_provisional v t
    rw [←hS] at hs'
    rw [←hT] at ht'
    by_cases h₁ : (U).normalize v.val s = s <;>
      by_cases h₂ : (U).normalize v.val t = t <;>
      simp only [decide_eq_true_eq,h₁,h₂,ite_true,ite_false] at hs' ht' ⊢ <;>
      dsimp [x,y] at * <;> omega

theorem messageShift_plain (m : S.Address) (v : ℤ → α) (h : m.row = .plain) :
    B.messageShift m v = 0 := by
  unfold messageShift templateMessageShift
  split
  · have he : m.row ≠ .unmarked := by rw [h]; decide
    rw [ite_eq_right he]
  · rfl

end StarHeight.Params.EarlyScales.Concrete
