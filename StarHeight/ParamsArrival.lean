module

public import StarHeight.ArrivalActual
public import StarHeight.ParamsDeepLocal
public import StarHeight.ParamsSend
public import StarHeight.ParamsFinish

/-! Installation of the two physical read laws for the concrete tests. -/

@[expose] public section
namespace StarHeight.Params.EarlyScales.Concrete.Valid
open OAI.GeneralizedStarHeight LocalMarkers RightRegular
open EarlyPlan EarlyState EpisodeTerminal DeepHead DeepFilter DeepStop
open scoped Classical

variable {α M : Type*} [Fintype α] [Nonempty α] [Monoid M] [Fintype M]
  {g K r : ℕ} [NeZero g]
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j} {T : FreeMonoid α →* M} {E : ℤ}
  {B : Concrete S S.clockCorrection T E} (V : B.Valid)

local notation "Q" => B.clocks.placement
local notation "D" => B.clocks.terminalSizes
local notation "P" => V.program
local notation "U" => B.clocks.normalization B.phases E
local notation "X" => V.tests
local notation "π" => ((2:ℤ)^r*B.ell)

theorem arrivalWindows : (P).ArrivalWindow V.mail := by
  have hN : (P).E.scale.restartLength = B.restart := rfl
  have hwidth : (P).E.scale.width = π := B.path_width V.index V.β' V.F V.σ
  have hlong := B.restart_large
  have hπ := V.width_pos
  apply (P).arrival_actual (U) (Q).sources B.clocks.tests V.β V.frameWindows V.hF B.positions_nonempty
  · omega
  · have hm := S.margin_pos
    have := B.adjust_room
    change ((D).adjustLength:ℤ) ≤ (P).E.scale.width
    omega
  intro f f' s b hb he
  have h₀ := B.clocks.lag_larger
  have hI := S.earlyEnd_nonneg
  have h := S.margin_pos
  have hA : (0:ℤ) ≤ (D).adjustLength := by positivity
  have hH := B.frontHead_le_stride V.hE
  have hL : (B.ell:ℤ) ≤ π := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by decide))
  exact (B.deepHeadWindow V.index V.β' V.F V.σ (s := s) (by omega) (by omega) he).1

theorem receiveCovariant : (P).CovariantMail V.mail := by
  have hp : (0:ℤ) < S.outerMod := by exact_mod_cast S.outerMod_pos
  exact (P).covariant_actual (U) (Q).sources B.clocks.tests V.β V.covariant hp
    (Q).referenceBands.slope_nonneg ((P).localTerm_translate V.earlyLaw.read)

theorem receivePayload_shift (i : Fin S.messageCount) (f v : ℤ → α) (k b : ℤ) (kind : Kind)
    (state : Space M × Memory M g K r) (a : ℤ)
    (hs : (X).payload.receive i f v k b kind state) :
    (X).payload.receive i (shiftStream f a) (shiftStream v a) (k-a) (b-a) kind state := by
  let m := S.messageCode i
  let z := k-(B.streamFields v).offset i
  have hshift (u : ℤ → α) : shiftStream u a = StreamShift.shift u (-a) := by
    funext i
    simp [shiftStream,StreamShift.shift]
  change (P).arrival V.mail m f v k z b kind state at hs
  change (P).arrival V.mail m (shiftStream f a) (shiftStream v a) (k-a)
    (k-a-(B.streamFields (shiftStream v a)).offset i) (b-a) kind state
  rw [B.streamFields_shift,hshift f,hshift v,show k-a-(B.streamFields v).offset i = z+(-a) by
    unfold z;ring,sub_eq_add_neg k a,sub_eq_add_neg b a]
  exact ((P).arrival_shift V.mail m f v k z b (-a) V.receiveCovariant kind state).mpr hs

theorem receivePayload_local (f f' v : ℤ → α) (k b e : ℤ) (mode : Bool) (p : List α)
    (state : Space M × Memory M g K r) (i : Fin S.messageCount) (kind : Kind)
    (hs : (X).ReceiveAt f v k b e mode p state i kind)
    (he : AgreesOn f f' k e) (hb : b ≤ e) (hp : kind = .nextSender → b+(X).promiseMin ≤ e) :
    (X).payload.receive i f' v k b kind state := by
  let w : ShortStream α (D).spacing := ⟨v,hs.1.period⟩
  let t := k - (B.streamFields v).offset i
  have hN : (P).E.scale.restartLength = (B.restart.toNat:ℤ) := (P).length
  have hoff : (B.streamFields v).offset i ≤ (P).E.scale.restartLength := by
    rw [show v = w.val from rfl,B.streamFields_offset]
    exact B.path_offset_fit V.index V.β' V.F V.σ _ _
  have hstop := hs.1.stopped
  refine (P).arrival_congr V.mail (S.messageCode i) V.arrivalWindows
    (t := t) (fields := ⟨(B.streamFields v).row i,(B.streamFields v).middle i,
        B.messageShift (S.messageCode i) v⟩)
    (G := B.trackingDistance) (next := fun z => z=b ∧ p ≠ []) (kind := kind)
    hstop (by unfold t;omega) hb he ?_ state hs.2.2
  intro h
  have hlen := hp h
  change b+((B.trackingDistance.toNat+(D).adjustLength:ℕ):ℤ) ≤ e at hlen
  have hi : (P).I ≤ (P).E.scale.width := B.path_early_room V.index V.β' V.F V.σ
  have hw : (P).E.scale.width = π := B.path_width V.index V.β' V.F V.σ
  have hπ := V.width_pos
  unfold trackingDistance at hlen
  omega

theorem physical_covariant : (X).Covariant :=
  B.testsCovariant V.index V.β' V.F V.σ V.β (B.sendPayload_shift V.index V.β' V.F V.σ V.β)
    V.receivePayload_shift

theorem physical_local : (X).Local :=
  B.testsLocal V.index V.β' V.F V.σ V.β V.hE (B.sendPayload_local V.index V.β' V.F V.σ V.β V.hE)
    V.receivePayload_local

end StarHeight.Params.EarlyScales.Concrete.Valid
