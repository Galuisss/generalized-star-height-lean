module

public import StarHeight.ParamsConcretePhases
public import StarHeight.ParamsFrontPure
public import StarHeight.ParamsConcreteProgram
public import StarHeight.AdvancedMail

/-! The fixed finite enumeration of deep messages and its physical fields. -/

@[expose] public section

open OAI.GeneralizedStarHeight RightRegular
open StarHeight.EarlyPlan StarHeight.EpisodeOuter StarHeight.DeepFilter
open scoped Classical

namespace StarHeight.Params.EarlyScales

variable {α M : Type*} [Fintype α] [Monoid M] [Fintype M]
  {g K r k : ℕ}
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}

def copiesPerMessage : ℕ := 2*(128*EpisodeClock.netSize)+5

variable (S : EarlyScales C g (Fintype.card M) j)

noncomputable def messageRadius : ℕ := (4*S.margin).toNat

omit [Fintype α] [Monoid M] in
theorem messageRadius_eq : (S.messageRadius : ℤ) = 4*S.margin :=
  Int.toNat_of_nonneg (mul_nonneg (by decide) S.margin_pos.le)

abbrev Address := Message M (Program.AdvancedHead S.messageRadius r) g K r S.messageRadius

noncomputable def messageCount : ℕ :=
  Fintype.card (S.Address × Fin copiesPerMessage)

noncomputable def messageCode (i : Fin S.messageCount) : S.Address :=
  (Message.repeated copiesPerMessage i).1

noncomputable def indices : Finset (Fin S.messageCount) :=
  Finset.univ.filter (fun i => |(S.messageCode i).delta| ≤ S.margin)

omit [Fintype α] [Monoid M] in
theorem mem_indices (i : Fin S.messageCount) : i ∈ S.indices ↔ |(S.messageCode i).delta| ≤ S.margin := by
  simp [indices]

noncomputable def clockCorrection (i : Fin S.messageCount) : ℤ :=
  if i ∈ S.indices then (S.messageCode i).correction else 0

omit [Fintype α] [Monoid M] in
theorem clockCorrection_eq {i : Fin S.messageCount} (hi : i ∈ S.indices) :
    S.clockCorrection i = (S.messageCode i).correction := ite_eq_left hi

omit [Monoid M] in
theorem clockCorrection_bound (i : Fin S.messageCount) : |S.clockCorrection i| ≤ S.margin := by
  unfold clockCorrection
  split_ifs with hi
  · have h := (S.mem_indices i).mp hi
    unfold Message.correction
    split
    · exact h
    · simpa only [abs_zero] using S.margin_pos.le
  · simpa only [abs_zero] using S.margin_pos.le

omit [Fintype α] [Monoid M] in
theorem message_copies (m : S.Address) :
    ∃ L : Finset (Fin S.messageCount), L.card = copiesPerMessage ∧ ∀ i ∈ L, S.messageCode i = m :=
  Message.copies copiesPerMessage m

omit [Monoid M] in
theorem active_message_copies (m : S.Address) (hm : |m.delta| ≤ S.margin) :
    ∃ L : Finset (Fin S.messageCount), L.card = copiesPerMessage ∧ L ⊆ S.indices ∧
      ∀ i ∈ L, S.messageCode i = m := by
  obtain ⟨L,hL,h⟩ := S.message_copies m
  exact ⟨L,hL,fun i hi => (S.mem_indices i).mpr (by rw [h i hi]; exact hm),h⟩

theorem exists_message_concrete (j : EarlyPlan.Label M g K → Fin g) (T : FreeMonoid α →* M)
    (E : ℤ) (hE : 0 ≤ E) :
    ∃ (r : ℕ) (C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r)
      (S : EarlyScales C g (Fintype.card M) j), Nonempty (Concrete S S.clockCorrection T E) := by
  obtain ⟨r,⟨C⟩⟩ := EpisodeCompetition.compact_exists (EarlyPlan.Label M g K) K
  obtain ⟨S⟩ := exists_scales (C := C) (j := j) (m := Fintype.card M)
  exact ⟨r,C,S,S.exists_concrete S.clockCorrection T E hE⟩

namespace Concrete

variable {S} {T : FreeMonoid α →* M} {E : ℤ} (B : Concrete S S.clockCorrection T E)

noncomputable def fields (c : Template α B.clocks.terminalSizes.spacing) : Positions (Fin S.messageCount) :=
  { Message.fields S.messageCode (B.offsets c) with clockCorrection := S.clockCorrection }

noncomputable def streamFields (v : ℤ → α) : Positions (Fin S.messageCount) :=
  if h : DeepCross.ShortPeriod B.clocks.terminalSizes.spacing v then B.fields (ShortStream.template ⟨v,h⟩)
  else { Message.fields S.messageCode (fun _ => 0) with clockCorrection := S.clockCorrection }

theorem streamFields_of_short (v : ShortStream α B.clocks.terminalSizes.spacing) :
    B.streamFields v.val = B.fields v.template := by
  unfold streamFields
  rw [dite_eq_left v.property]

theorem streamFields_offset (v : ShortStream α B.clocks.terminalSizes.spacing) (i : Fin S.messageCount) :
    (B.streamFields v.val).offset i = B.offsets v.template i := by rw [B.streamFields_of_short]; rfl

theorem streamFields_shift (v : ℤ → α) (z : ℤ) :
    B.streamFields (shiftStream v z) = B.streamFields v := by
  by_cases hv : DeepCross.ShortPeriod B.clocks.terminalSizes.spacing v
  · let w : ShortStream α B.clocks.terminalSizes.spacing := ⟨v,hv⟩
    change B.streamFields (w.shift z).val = B.streamFields w.val
    rw [B.streamFields_of_short,B.streamFields_of_short,ShortStream.template_shift]
  · unfold streamFields
    rw [dite_eq_right (fun h => hv ((shortPeriod_shiftStream v z).mp h)),dite_eq_right hv]

noncomputable def constantTemplate [Nonempty α] : Template α B.clocks.terminalSizes.spacing :=
  ShortStream.template (⟨fun _ => Classical.choice (inferInstance : Nonempty α),
    ⟨1,by decide,by have := B.clocks.terminalSizes.spacing_ge; omega,fun _ => rfl⟩⟩ :
      ShortStream α B.clocks.terminalSizes.spacing)

theorem constantTemplate_small [Nonempty α] : B.constantTemplate.period < S.periodFloor := by
  let v : ShortStream α B.clocks.terminalSizes.spacing := ⟨fun _ => Classical.choice (inferInstance : Nonempty α),
    ⟨1,by decide,by have := B.clocks.terminalSizes.spacing_ge; omega,fun _ => rfl⟩⟩
  have hv : DeepCross.ShortPeriod S.periodFloor v.val :=
    ⟨1,by decide,by have := S.floor_large; omega,fun _ => rfl⟩
  change v.template.period < S.periodFloor
  exact (shortPeriod_iff_template (d₀ := S.periodFloor) v).mp hv

/-- Small templates share this set of residues for the early receiving test. -/
noncomputable def referenceFields [Nonempty α] : Positions (Fin S.messageCount) :=
  B.fields B.constantTemplate

theorem streamFields_same_width [Nonempty α] (v : ShortStream α B.clocks.terminalSizes.spacing)
    (hv : DeepCross.ShortPeriod S.periodFloor v.val) (i : Fin S.messageCount) :
    (B.streamFields v.val).offset i ≡ B.referenceFields.offset i [ZMOD ((2:ℤ)^r*B.ell)] := by
  rw [B.streamFields_offset]
  exact B.offsets_same_width_small ((shortPeriod_iff_template v).mp hv) B.constantTemplate_small i

theorem streamFields_same_clock [Nonempty α] (v : ShortStream α B.clocks.terminalSizes.spacing)
    (i : Fin S.messageCount) :
    (B.streamFields v.val).offset i ≡ B.referenceFields.offset i [ZMOD (B.clocks.final.period : ℤ)] := by
  rw [B.streamFields_offset]
  exact B.offsets_same_clock _ _ i

noncomputable def mail [NeZero g] (hIndex : ∀ a, j a = a.2.1.j)
    (β : EarlyState.Shift M (EarlyState.Space M) (ZMod 2) g)
    (F : (ℤ → α) → ℤ → EarlyState.Frame M) (σ : List α → V M)
    (βₒ : (Fin g → Entry M) → V M) :
    Program.Mail α B.clocks.Value M (Program.AdvancedHead S.messageRadius r) g K r S.periodFloor B.restart.toNat
      S.messageRadius (B.program hIndex β F σ) :=
  (B.program hIndex β F σ).advancedMail (B.clocks.normalization B.phases E)
    B.clocks.placement.sources B.clocks.tests βₒ

end Concrete

end StarHeight.Params.EarlyScales
