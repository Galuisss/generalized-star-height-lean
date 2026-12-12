module

public import StarHeight.DeepRecordCommit
public import StarHeight.DeepConcreteMiddle
public import StarHeight.ParamsConcreteBounds
public import StarHeight.ParamsMessage

@[expose] public section

namespace StarHeight.Params.EarlyScales.Concrete

open OAI.GeneralizedStarHeight LocalMarkers RightRegular
open StarHeight.EpisodeOuter StarHeight.EpisodeTerminal StarHeight.DeepHead
open StarHeight.EarlyPlan StarHeight.EarlyState StarHeight.DeepStop StarHeight.DeepTracking
open scoped Classical

variable {α M : Type*} [Fintype α] [Nonempty α] [Monoid M] [Fintype M]
  {g K r : ℕ} [NeZero g]
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j}
  {T : FreeMonoid α →* M} {E : ℤ} (B : Concrete S S.clockCorrection T E)

local notation "D" => B.clocks.terminalSizes
local notation "π" => ((2:ℤ)^r*B.ell)

omit [Nonempty α] in
set_option maxHeartbeats 1700000 in
theorem concrete_record_post (hIndex : ∀ a, j a = a.2.1.j)
    (β : Shift M (Space M) (ZMod 2) g) (F : (ℤ → α) → ℤ → Frame M) (σ : List α → V M)
    (βₒ : (Fin g → Entry M) → V M)
    (hE : 0 ≤ E) {f : ℤ → α} (v : ShortStream α (D).spacing)
    {s a e t k b δ available : ℤ} {x : Space M} {m : S.Address} {n : ℕ} {kind : Kind}
    {next : ℤ → Prop} :
    let Q := B.program hIndex β F σ
    ∀ (_R : Q.Path (B.mail hIndex β F σ βₒ) m f v.val s a e x),
      t = Q.pivot f v.val s+(n : ℤ)*B.restart →
      k = Q.pivot f v.val s+a+(n : ℤ)*B.restart →
      28*B.restart < 100*a → 100*a < 30*B.restart →
      AgreesOn f v.val (Q.E.center s) k →
      (m.row ≠ .marked → δ = Q.pivot f v.val s - Q.E.normalize v.val s) →
      δ ≤ Q.E.scale.width →
      Stops Q.E f ⟨m.row,m.middle,δ⟩ t B.trackingDistance available next
        (Parameters.mismatch f v.val k available) kind b →
      AgreesOn f v.val k (k+B.trackingDistance) →
      (∀ i : ℕ, 0 < i → AgreesOn f v.val (Q.E.center s) (Q.pivot f v.val s+(i : ℤ)*B.restart+B.trackingDistance) →
        DeepStop.StandardHead Q.E f v.val (Q.pivot f v.val s+(i : ℤ)*B.restart)) →
      (((kind = .absorb ∨ kind = .nextSender) →
          Q.moveRecord m f v.val k (t+B.restart) = Q.run.record f (t+B.restart)) ∧
        (kind ≠ .noDisagreement → Q.recordOut m f v.val k b kind = Q.run.record f b)) := by
  intro Q R ht hk hOffset hOffset' hpre hShift hδ hStop hSeen hStd
  have hN : (B.restart.toNat : ℤ) = B.restart := B.restart_cast
  have hLen : Q.E.scale.restartLength = B.restart := rfl
  have hWidth : Q.E.scale.width = π := by
    change ((2^r : ℕ) : ℤ)*B.ell = _
    push_cast
    rfl
  have hI : Q.I = S.earlyEnd := by
    unfold Program.I
    change B.recordLayout.boundary (Fin.last g) = S.earlyEnd
    rw [B.recordLayout_boundary]
    rfl
  have hLag := B.clocks.early_le_lag
  have hHi := B.center_offset_bounds.2
  have hLo := B.center_offset_bounds.1
  have hFront := B.frontHead_le_stride hE
  have hPi := B.stride_le_width
  have hπ : 0 < π := by have := B.ell_pos; positivity
  have hBig := B.restart_large
  have hEarly := S.earlyEnd_nonneg
  have hAdj : (D).adjustLength ≤ π := by
    have h := B.adjust_room
    have := S.margin_pos
    omega
  have hSq : (Q.E.searches.d : ℤ)^2 ≤ π := by
    have h := Q.E.adjustMin
    change (D).spacing^2 ≤ (D).adjustLength at h
    have hInt : ((D).spacing : ℤ)^2 ≤ (D).adjustLength := by exact_mod_cast h
    exact hInt.trans hAdj
  have hCard : (Fintype.card M : ℤ)*S.periodFloor ≤ π := by
    have hd := mul_le_mul_of_nonneg_left (show (S.periodFloor : ℤ) ≤ (D).spacing
      from by exact_mod_cast B.floor_le_terminal) (show (0:ℤ) ≤ Fintype.card M by positivity)
    have he : (D).monoidCard = Fintype.card M := rfl
    have hP := sq_nonneg ((D).spacing : ℤ)
    unfold TerminalSizes.adjustLength at hAdj
    push_cast at hAdj
    rw [he] at hAdj
    omega
  have hBase := sender_base_range Q.geometry.bounds R.sender
  change s-5*Q.E.scale.width ≤ Q.pivot f v.val s ∧ Q.pivot f v.val s ≤ s+Q.E.scale.width at hBase
  rw [hWidth] at hBase
  have hMid (u : ℤ) : Q.E.center u = u+B.clocks.lag+(D).offset α := rfl
  have hM : B.trackingDistance = 21*π := rfl
  have hPos : 0 ≤ (n : ℤ)*B.restart := mul_nonneg (by positivity) (by omega)
  have hOut := R.record_post (j := n) (by rwa [hN]) (by rwa [hN]) hpre hShift hδ
    (by omega) (by rw [hLen]; omega) (by omega)
    (by rw [hMid]; omega) (by rw [hMid]; omega)
    (fun u i => by rw [hMid]; have he := Q.layout_pos_le i; rw [hI] at he; omega)
    hStop hSeen (by rw [hMid]; omega)
    (fun i hi he => by rw [hN] at he ⊢; exact hStd i hi he)
    (fun hSmall hSlots => B.small_base_of_surviving_slot hIndex β F σ hE v hSmall
      (by omega) hSlots)
    (by rw [hN]; omega)
    (by
      dsimp only
      rw [hN]
      by_cases hn : n=0
      · have hk' : k = Q.pivot f v.val s+a := by simp [hk,hn]
        rw [ite_eq_left hn,hk',hI]
        exact ⟨by omega,by omega⟩
      · rw [ite_eq_right hn,hI]
        exact ⟨by omega,by omega⟩)
    (by rw [hI]; omega)
    (by rw [hMid]; omega)
    (by rw [hN]; omega)
    (by rw [hN,hI]; omega)
    (by rw [hMid,hI]; exact ⟨by omega,by omega⟩)
  rwa [hN] at hOut

end StarHeight.Params.EarlyScales.Concrete
