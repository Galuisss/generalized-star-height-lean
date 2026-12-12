module

public import StarHeight.DeepPack
public import StarHeight.ParamsDeepTests

@[expose] public section

namespace StarHeight.Params.EarlyScales.Concrete

open OAI.GeneralizedStarHeight RightRegular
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

omit [Nonempty α] in
set_option maxHeartbeats 1300000 in
/-- The message for a concrete sender uses an active address and supplies
exactly the geometry read at each copy of that address. -/
theorem packet_at_concrete_cut (hIndex : ∀ a, j a = a.2.1.j)
    (β : Shift M (Space M) (ZMod 2) g)
    (F : (ℤ → α) → ℤ → Frame M) (σ : List α → V M)
    (βₒ : (Fin g → Entry M) → V M)
    (f : ℤ → α) (v : ShortStream α (D).spacing) (s k : ℤ) (middle : Bool)
    (a : Space M × Memory M g K r) :
    let Q := B.program hIndex β F σ
    let V := B.tests hIndex β F σ βₒ
    let b := data Q.E f v.val s (Q.contactOrigin f s)
    ∃ m : S.Address, |m.delta| ≤ S.margin ∧ m.middle = middle ∧
      Q.dispatch (B.mail hIndex β F σ βₒ) m f v.val s k a ∧
      ∀ i, S.messageCode i = m → i ∈ V.indices v.val ∧ V.IndexMatches v.val i b s := by
  let Q := B.program hIndex β F σ
  let V := B.tests hIndex β F σ βₒ
  let mail := B.mail hIndex β F σ βₒ
  let c := Q.contactOrigin f s
  let b := data Q.E f v.val s c
  let θ := B.phaseClass v (c.getD s)
  have hB : |b.roundShift| ≤ S.margin :=
    data_shift_bound Q.E f v.val s S.margin_pos.le (fun t ht => (Q.contactOrigin_spec ht).2.1)
  have hShift : |b.roundShift| ≤ S.messageRadius := by
    rw [S.messageRadius_eq]
    have h := S.margin_pos
    omega
  have hRes : 0 ≤ b.roundResidue ∧ b.roundResidue < (2 : ℕ)^r := by
    have hmod : 0 < Q.E.scale.modulus := Q.E.same_modulus ▸ Q.E.searches.B_pos
    exact data_residue_range Q.E f v.val s c hmod
  let m : S.Address := Q.packetFor mail f v.val s k middle θ a hShift hRes
  have hDelta : m.delta = b.roundShift := Message.pack_delta ..
  have hR : ((m.marker.val : ℕ) : ℤ) = b.roundResidue := Message.pack_marker ..
  have hActive : |m.delta| ≤ S.margin := by rwa [hDelta]
  refine ⟨m,hActive,rfl,Q.packet_dispatch mail f v.val s k middle θ a hShift hRes,?_⟩
  intro i hi
  have hi' : i ∈ S.indices := (S.mem_indices i).mpr (hi.symm ▸ hActive)
  have hFields : V.positions v.val = B.fields v.template := B.streamFields_of_short v
  refine ⟨hi',?_⟩
  have hCorr : m.correction = b.clockCorrection := by
    unfold Message.correction
    rw [hDelta]
    exact data_correction Q.E f v.val s c
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hFields]
    exact congrArg Message.row hi
  · rw [hFields]
    change S.clockCorrection i = b.clockCorrection
    rw [S.clockCorrection_eq hi',hi,hCorr]
  · rw [hFields]
    change (S.messageCode i).delta = b.roundShift
    rwa [hi]
  · rw [hFields]
    change ((S.messageCode i).marker.val : ℤ) = b.roundResidue
    rwa [hi]
  · intro hm
    change B.messageShift (S.messageCode i) v.val = b.base - (U).normalize v.val s
    rw [hi]
    cases hc : c with
    | none =>
      have har : m.row = .plain := by
        change (data Q.E f v.val s c).row = _
        rw [hc,data_plain]
      rw [B.messageShift_plain m v.val har]
      have he : b.base = (U).normalize v.val s := by
        change (data Q.E f v.val s c).base = _
        rw [hc,data_plain]
        rfl
      rw [he,sub_self]
    | some t =>
      cases ht : Q.E.η f t with
      | some u =>
        have he : b.row = .marked := by dsimp only [b]; rw [hc,data_marked Q.E ht]
        exact (hm he).elim
      | none =>
        have hb : b = ⟨.unmarked,(U).normalize v.val t,t-s,t-s,0⟩ := by
          dsimp only [b]
          rw [hc,data_unmarked Q.E ht]
          rfl
        have hrow : m.row = .unmarked := by change b.row = _; rw [hb]
        have hδ : m.delta = t-s := by rw [hDelta,hb]
        have hclass : m.phaseClass = B.phaseClass v t := by
          change θ = _
          unfold θ
          rw [hc,Option.getD_some]
        have hC : Q.contactOrigin f s = some t := hc
        have hBits := Q.contactBits_of_contact (U) v hC
        have hStandard : m.standard = decide ((U).normalize v.val s=s) := by
          change (Q.contactBits (U) f v.val s).1 = _
          rw [hBits]
          rfl
        have hWrapped : m.wrapped = decide ((U).provisional v t < (U).provisional v s) := by
          change (Q.contactBits (U) f v.val s).2 = _
          rw [hBits]
          rfl
        have hStdContact : (m.head.row m.delta).standard = decide ((U).normalize v.val t=t) := by
          change ((Q.encodeAdvanced (h := S.messageRadius) (U) f v.val s k).row m.delta).standard = _
          rw [Q.encodeAdvanced_row (U) _ _ _ _ _ (hActive.trans (by
            rw [S.messageRadius_eq]; have := S.margin_pos; omega)),hδ]
          unfold Program.encodeAdvancedRow
          dsimp only
          rw [add_sub_cancel]
          rfl
        rw [hb]
        exact B.messageShift_correct v s t m hrow hδ hclass hStandard hStdContact hWrapped

end StarHeight.Params.EarlyScales.Concrete
