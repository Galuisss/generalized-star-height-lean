module

public import StarHeight.ParamsFinish
public import StarHeight.DeepPromise

@[expose] public section

namespace StarHeight.Params.EarlyScales.Concrete.Valid

open OAI.GeneralizedStarHeight WordIntervals RightRegular
open EpisodeTerminal DeepHead DeepStop DeepTracking DeepLanguage EarlyPlan EarlyState
open scoped Classical

variable {α M : Type*} [Fintype α] [Nonempty α] [Monoid M] [Fintype M]
  {g K r : ℕ} [NeZero g]
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j} {T : FreeMonoid α →* M} {E : ℤ}
  {B : Concrete S S.clockCorrection T E} (V : B.Valid)

local notation "P" => V.program
local notation "X" => V.tests
local notation "D" => B.clocks.terminalSizes
local notation "π" => ((2:ℤ)^r*B.ell)

theorem deep_send_extent {f : ℤ → α} {s k e : ℤ}
    (v : ShortStream α (D).spacing) {i : Fin S.messageCount}
    {state : Space M × Memory M g K r}
    (hs : (P).run.Reach f s) (he : (P).run.Reach f e) (hse : s < e)
    (hSend : (X).SendAt f v.val s k state i) :
    s < k ∧ k ≤ e ∧ (X).promiseMin ≤ (piece f s k).length := by
  let A := (P).E
  let base := (data A f v.val s ((P).contactOrigin f s)).base
  let off := B.offsets v.template i
  have hBounds : A.Bounds := (P).geometry.bounds
  have hN : A.scale.restartLength = B.restart := rfl
  have hWidth : A.scale.width = π := B.width_eq
  have hπ : 0 < π := by have := B.ell_pos; positivity
  have hLarge := B.restart_large
  have hRange := sender_base_range hBounds hSend.2.2.2.1
  change s-5*A.scale.width ≤ base ∧ base ≤ s+A.scale.width at hRange
  rw [hWidth] at hRange
  have hk : k = base+off := hSend.2.1.trans (congrArg (base+·) (B.streamFields_offset v i))
  have hOffset := (B.offset_actual v.template i).2.2.2
  change 28*B.restart < 100*off ∧ 100*off < 30*B.restart at hOffset
  have hLen := (A.length_bounds hBounds f s).1
  have hFit := Boundaries.next_fits hBounds (P).long he hs hse
  change (A.evaluate f s).ending ≤ e at hFit
  rw [hN,hWidth] at hLen
  have hsk : s < k := by omega
  refine ⟨hsk,by omega,?_⟩
  apply Int.ofNat_le.mp
  rw [length_piece hsk.le]
  change (((B.trackingDistance.toNat+(D).adjustLength : ℕ)):ℤ) ≤ k-s
  have hG : B.trackingDistance = 21*π := rfl
  have hG₀ : 0 ≤ B.trackingDistance := by rw [hG]; omega
  rw [Nat.cast_add,Int.toNat_of_nonneg hG₀,hG]
  have := B.adjust_room
  have := S.margin_pos
  omega

theorem candidate_send_prefix {f : ℤ → α} {s e : ℤ}
    (v : ShortStream α (D).spacing) (m : S.Address) (hm : |m.delta| ≤ S.margin)
    (hC : (X).Covariant) (hs : (P).run.Reach f s) (he : (P).run.Reach f e) (hse : s < e)
    {state : Space M × Memory M g K r}
    (hSend : ∀ i, S.messageCode i = m → (X).SendAt f v.val s
      ((data (P).E f v.val s ((P).contactOrigin f s)).base+B.offsets v.template i) state i) :
    ∃ w, w ∈ (X).send (state,[]) ∧ w <+: piece f s e ∧ (X).promiseMin ≤ w.length := by
  obtain ⟨C₁,hCard,_,hCopy⟩ := S.active_message_copies m hm
  obtain ⟨i,hi⟩ : C₁.Nonempty := Finset.card_pos.mp (by rw [hCard]; unfold copiesPerMessage; omega)
  let k := (data (P).E f v.val s ((P).contactOrigin f s)).base+B.offsets v.template i
  have hS : (X).SendAt f v.val s k state i := hSend i (hCopy i hi)
  obtain ⟨hsk,hke,hLen⟩ := V.deep_send_extent v hs he hse hS
  refine ⟨piece f s k, ?_, ⟨piece f k e, (piece_append f hsk.le hke).symm⟩,hLen⟩
  have hSize : s+(piece f s k).length = k := by have := length_piece (f := f) hsk.le; omega
  exact Tests.send_of_at hC (Tests.realizes_interval f hsk.le) (hSize.symm ▸ hS) List.nil_prefix

end StarHeight.Params.EarlyScales.Concrete.Valid
