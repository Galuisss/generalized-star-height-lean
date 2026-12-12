module

public import StarHeight.DeepObservation
public import StarHeight.DeepVetoPlan
public import StarHeight.ParamsConcreteDeep

@[expose] public section

open OAI.GeneralizedStarHeight LocalMarkers
open StarHeight.EpisodeTerminal StarHeight.EpisodeTerminal.Parameters
open StarHeight.DeepHead StarHeight.DeepFilter StarHeight.DeepStop StarHeight.DeepTracking
open StarHeight.DeepPhysicalSeparation StarHeight.DeepCross StarHeight.DeepKeepGrid
open scoped Classical

namespace StarHeight.Params.EarlyScales.Concrete

variable {α M : Type*} [Fintype α] [Monoid M] [Fintype M]
  {g K r : ℕ}
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j}
  {T : FreeMonoid α →* M} {E : ℤ} (B : Concrete S S.clockCorrection T E)

local notation "A" => B.parameters
local notation "D" => B.clocks.terminalSizes

variable {f : ℤ → α} {s e q : ℤ}

/-- All copies of the same transmitted data see the same disagreement.
The actual clock budget therefore selects a copy before choosing its
padding count and the receiver's available window. -/
theorem choose_disagreement_index (Bnd : (A).Bounds) (hE : 0 ≤ E)
    (v : ShortStream α (D).spacing) (m : S.Address) (hm : |m.delta| ≤ S.margin) {M₀ : ℕ}
    {I : ℤ} {Δ : Set ℤ} {legal : (ℤ → α) → ℤ → Prop} {contact : Option ℤ} {mid : Bool}
    {F : Positions (Fin S.messageCount)}
    (hSend : ∀ i, S.messageCode i = m → Sender (A) f v.val legal Δ I s (B.offsets v.template i) contact mid)
    (hPlans : ∀ i, S.messageCode i = m →
      VetoPlan (A) f v.val s (B.offsets v.template i) contact S.indices F i M₀ B.trackingTolerance)
    (hCorrection : ∀ i, S.messageCode i = m →
      (B.fields v.template).clockCorrection i = (data (A) f v.val s contact).clockCorrection)
    (hScales : B.deepScales = ⟨(A).scale.restartLength,(A).scale.stride,B.trackingDistance,
      B.trackingTolerance,(A).lag⟩)
    (hRough : ∀ i hm', (hPlans i hm').rough ≤ B.trackingTolerance)
    (hLong : 11*(A).scale.width < (A).scale.restartLength)
    (hRoom : 21*(A).scale.width ≤ B.trackingDistance)
    (hClock : (A).clock (A).scale.restartLength = 0)
    (hq : MarkerSearch.FirstAfter {x | f x ≠ v.val x} ((A).center s) q)
    (hBase : (data (A) f v.val s contact).base ≤ q) (hQend : q < e)
    (hWhole : Boundaries (A) f s e) (hse : s < e)
    (hCenter : (A).center s - s ≤ B.trackingDistance)
    (hStd : ∀ j : ℕ, 0 < j →
      (data (A) f v.val s contact).base + (j : ℤ) * (A).scale.restartLength + B.trackingDistance ≤ q →
      StandardHead (A) f v.val ((data (A) f v.val s contact).base + (j : ℤ) * (A).scale.restartLength)) :
    let O := wideObservation q S.compensationLimit
    let base := (data (A) f v.val s contact).base
    ∃ i ∈ S.indices, S.messageCode i = m ∧
      Decodes B.deepScales (A).clock (A).badClock (B.fields v.template) S.indices S.positions
        (base+B.offsets v.template i) O i := by
  let O := wideObservation q S.compensationLimit
  let base := (data (A) f v.val s contact).base
  have hAnchor : (A).adjustedAnchor f v.val q ∈ O.anchors :=
    mem_wideObservation_anchors (B.adjustment_bound f v.val q)
  apply B.find_message_index hE v m hm base O (fun a ha => wideObservation_anchors ha)
  intro i hi
  let V := hPlans i hi
  have hR : V.rough ≤ B.trackingTolerance := hRough i hi
  have hD : (A).span+(A).normalizationBound ≤ V.rough := by
    have := V.rough_room
    have := V.base_nonnegative
    omega
  have hTrue := grid_retains_index Bnd (B.fields v.template) i B.trackingDistance B.trackingTolerance
    (hSend i hi) hLong hRoom V.base_upper (hCorrection i hi) V.clock_kernel V.norm_clock
    V.block_width V.width_stride hClock V.base_rough (V.rough_room.trans hR) (hD.trans hR) V.missing hWhole .start hse
    hq hBase hQend hCenter hStd (wideObservation_position q S.compensationLimit) hAnchor
  rw [hScales]
  exact hTrue


theorem choose_uninterrupted_index (hE : 0 ≤ E)
    (v : ShortStream α (D).spacing) (m : S.Address) (hm : |m.delta| ≤ S.margin)
    (base : ℤ)
    (hGrid : ∃ j : ℕ, e = base + (j : ℤ)*B.deepScales.N) (hG : 0 ≤ B.deepScales.G) :
    ∃ i ∈ S.indices, S.messageCode i = m ∧
      Decodes B.deepScales (A).clock (A).badClock (B.fields v.template) S.indices S.positions
        (base+B.offsets v.template i) (wideObservation e S.compensationLimit) i := by
  let O := wideObservation e S.compensationLimit
  have hAnchor : e ∈ O.anchors := mem_wideObservation_anchors ⟨by omega,by
    have hh : 0 ≤ (S.compensationLimit : ℤ) := by positivity
    omega⟩
  apply B.find_message_index hE v m hm base O (fun a ha => wideObservation_anchors ha)
  intro i _
  obtain ⟨j,hj⟩ := hGrid
  apply retains_near hAnchor
  change EpisodeDeep.CloseMod B.deepScales.N B.deepScales.G
    (O.position - (base+B.offsets v.template i) + B.offsets v.template i)
  refine ⟨j, ?_⟩
  rw [wideObservation_position]
  have he : e-(base + B.offsets v.template i)+B.offsets v.template i-(j : ℤ)*B.deepScales.N = 0 :=
    by omega
  rwa [he,abs_zero]

end StarHeight.Params.EarlyScales.Concrete
