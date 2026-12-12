module

public import StarHeight.ParamsDecodeShift
public import StarHeight.ParamsConcreteDeep
public import StarHeight.DeepLanguage

/-! Install the geometric fields and the mail operations of the deep word tests. -/

@[expose] public section

open OAI.GeneralizedStarHeight RightRegular
open StarHeight.EarlyPlan StarHeight.EpisodeOuter StarHeight.DeepLanguage
open StarHeight.DeepHead StarHeight.DeepTracking
open scoped Classical

namespace StarHeight.Params.EarlyScales.Concrete

variable {α M : Type*} [Fintype α] [Nonempty α] [Monoid M] [Fintype M]
  {g K r : ℕ} [NeZero g]
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j}
  {T : FreeMonoid α →* M} {E : ℤ} (B : Concrete S S.clockCorrection T E)

local notation "D" => B.clocks.terminalSizes
local notation "π" => ((2:ℤ)^r*B.ell)

set_option maxHeartbeats 1200000 in
noncomputable def tests (hIndex : ∀ a, j a = a.2.1.j)
    (β : EarlyState.Shift M (EarlyState.Space M) (ZMod 2) g)
    (F : (ℤ → α) → ℤ → EarlyState.Frame M) (σ : List α → V M)
    (βₒ : (Fin g → Entry M) → V M) :
    Tests α B.clocks.Value (Fin S.messageCount) (EarlyState.Space M × Memory M g K r) (EarlyState.Space M) := by
  let P := B.program hIndex β F σ
  refine {
    terminal := P.E
    positions := B.streamFields
    scales := B.deepScales
    indices := fun _ => S.indices
    early := P.S.positions
    Δ := P.Δ
    prediction := P.I
    adjustmentBounds := S.compensationLimit
    normalizeShift := fun v i => B.messageShift (S.messageCode i) v
    legal := B.phases.Legal
    contact := P.contactOrigin
    payload := P.payload (B.mail hIndex β F σ βₒ) S.messageCode (fun v i => (B.streamFields v).offset i)
    startState := fun x => (x,none)
    output := Prod.fst
    limit := (3*B.restart).toNat
    promiseMin := B.trackingDistance.toNat+(D).adjustLength
    padLength := B.restart.toNat
    period_bound := B.restart_cast
    sender_fit := ?_ }
  intro f v s i hs
  let w : ShortStream α (D).spacing := ⟨v,(P.E.seed_spec.mp hs.seed).1⟩
  have hP : (B.streamFields v).offset i = B.offsets w.template i := B.streamFields_offset w i
  have hWidth : P.E.scale.width = π := by
    change ((2^r : ℕ) : ℤ)*B.ell = _
    push_cast
    rfl
  have hB := sender_base_range P.geometry.bounds hs
  change s-5*P.E.scale.width ≤ (data P.E f v s (P.contactOrigin f s)).base ∧
    (data P.E f v s (P.contactOrigin f s)).base ≤ s+P.E.scale.width at hB
  rw [hWidth] at hB
  have hOff := (B.offset_actual w.template i).2.2.2
  have hNr := B.restart_large
  have hπ : 0 < π := by have := B.ell_pos; positivity
  have hc : ((3*B.restart).toNat : ℤ) = 3*B.restart :=
    Int.toNat_of_nonneg (by have := B.restart_positive; omega)
  rw [hP,hc]
  omega

omit [Nonempty α] in
theorem tests_positions_shift (hIndex : ∀ a, j a = a.2.1.j)
    (β : EarlyState.Shift M (EarlyState.Space M) (ZMod 2) g)
    (F : (ℤ → α) → ℤ → EarlyState.Frame M) (σ : List α → V M)
    (βₒ : (Fin g → Entry M) → V M) (v : ℤ → α) (z : ℤ) :
    (B.tests hIndex β F σ βₒ).positions (shiftStream v z) =
    (B.tests hIndex β F σ βₒ).positions v := by
  change B.streamFields (shiftStream v z) = B.streamFields v
  exact B.streamFields_shift v z

omit [Nonempty α] in
theorem tests_normalization_shift (hIndex : ∀ a, j a = a.2.1.j)
    (β : EarlyState.Shift M (EarlyState.Space M) (ZMod 2) g)
    (F : (ℤ → α) → ℤ → EarlyState.Frame M) (σ : List α → V M)
    (βₒ : (Fin g → Entry M) → V M) (v : ℤ → α) (z : ℤ) :
    (B.tests hIndex β F σ βₒ).normalizeShift (shiftStream v z) =
    (B.tests hIndex β F σ βₒ).normalizeShift v := by
  funext i
  change B.messageShift (S.messageCode i) (shiftStream v z) = B.messageShift (S.messageCode i) v
  exact B.messageShift_translate (S.messageCode i) v z

end StarHeight.Params.EarlyScales.Concrete
