module

public import StarHeight.ParamsConcreteFront
public import StarHeight.PathSetup

/-! The transport grid and its reading intervals on the chosen restart scale. -/

@[expose] public section

open OAI.GeneralizedStarHeight RightRegular
open StarHeight.EarlyPlan StarHeight.DeepHead StarHeight.DeepTracking
open scoped Classical

namespace StarHeight.Params.EarlyScales.Concrete

variable {α M : Type*} [Fintype α] [Monoid M] [Fintype M]
  {g K r k : ℕ} [NeZero g]
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j} {ε : Fin k → ℤ}
  {T : FreeMonoid α →* M} {E : ℤ} (B : Concrete S ε T E)
  (hIndex : ∀ a, j a = a.2.1.j)
  (β : EarlyState.Shift M (EarlyState.Space M) (ZMod 2) g)
  (F : (ℤ → α) → ℤ → EarlyState.Frame M) (σ : List α → V M)

local notation "P" => B.program hIndex β F σ
local notation "D" => B.clocks.terminalSizes
local notation "π" => ((2:ℤ)^r*B.ell)

omit [NeZero g] in
theorem path_width : (P).E.scale.width = π := by
  change ((2^r : ℕ) : ℤ)*B.ell = _
  push_cast
  rfl

omit [NeZero g] in
theorem path_early : (P).I = S.earlyEnd := by
  unfold Program.I
  change B.recordLayout.boundary (Fin.last g) = S.earlyEnd
  rw [B.recordLayout_boundary]
  rfl

omit [NeZero g] in
theorem path_adjustment_fit : ((P).E.adjustLength : ℤ) ≤ 2*(P).E.scale.width := by
  rw [B.path_width hIndex β F σ]
  have h := B.adjust_room
  have hp : 0 < π := by have := B.ell_pos; positivity
  have hM := S.margin_pos
  change ((D).adjustLength:ℤ) ≤ 2*π
  omega

omit [NeZero g] in
theorem path_tracking : B.trackingDistance ≤ 40*(P).E.scale.width := by
  rw [B.path_width hIndex β F σ]
  have hp : 0 < π := by have := B.ell_pos; positivity
  unfold trackingDistance
  omega

theorem pathSetup (hE : 0 ≤ E) : (P).PathSetup := by
  have hWidth := B.path_width hIndex β F σ
  have hI := B.path_early hIndex β F σ
  have hp : 0 < π := by have := B.ell_pos; positivity
  have hN := B.restart_large
  have hHead := (B.frontHead_le_stride hE).trans B.stride_le_width
  have hAdjust := B.adjust_room
  have hM := S.margin_pos
  refine ⟨?_,?_,fun p hp => (S.position_room hp).1.le,?_,?_,?_,?_⟩
  · intro p hp δ hδ
    obtain ⟨a,ha,b,hb,rfl⟩ := hδ
    rw [hI]
    have hp := S.position_room hp
    have ha := S.position_room ha
    have hb := S.position_room hb
    omega
  · obtain ⟨p,hp⟩ := B.positions_nonempty
    exact ⟨p,hp,p,hp,(sub_self p).symm⟩
  · change 100*(P).E.scale.width ≤ B.restart
    rw [hWidth]
    omega
  · intro t
    change t+B.clocks.lag+(D).offset α ≤ t+35*(P).E.scale.width
    rw [hWidth]
    have := B.center_offset_bounds.2
    omega
  · intro p hpos hsmall
    have h := B.restart_periods p hpos hsmall.le
    rw [← B.restart_cast] at h
    exact_mod_cast h
  · rw [hWidth]
    change (Fintype.card M:ℤ)*(D).spacing+40*π ≤ 28*B.restart/100
    have h : ((Fintype.card M : ℕ) : ℤ)*(D).spacing ≤ (D).adjustLength := by
      change (Fintype.card M:ℤ)*(D).spacing ≤
        (((D).spacing^2+(Fintype.card M)*(D).spacing : ℕ) : ℤ)
      push_cast
      have := sq_nonneg ((D).spacing : ℤ)
      omega
    omega

omit [NeZero g] in
theorem path_early_room : (P).I ≤ (P).E.scale.width := by
  rw [B.path_width hIndex β F σ,B.path_early hIndex β F σ]
  have hn := B.normalization_room
  have hm := S.menu.size_nonneg
  have hc := C.hp
  have hI := S.earlyEnd_nonneg
  have hU : 0 ≤ (B.clocks.normalization B.phases E).bound := by
    unfold Normalization.bound
    have := (B.clocks.normalization B.phases E).lead_nonneg
    positivity
  unfold EarlyScales.margin at hn
  omega

omit [NeZero g] in
theorem path_point_early {f v : ℤ → α} {s a : ℤ} {middle : Bool}
    {legal : (ℤ → α) → ℤ → Prop}
    (H : Sender (P).E f v legal (P).Δ (P).I s a ((P).contactOrigin f s) middle) :
    s+(P).I ≤ (P).point f v s := by
  have hBase : s-5*(P).E.scale.width ≤ (data (P).E f v s ((P).contactOrigin f s)).base :=
    (sender_base_range (P).geometry.bounds H).1
  have hl : (P).I ≤ (P).E.scale.width := B.path_early_room hIndex β F σ
  have hw : 0 < (P).E.scale.width := (P).geometry.bounds.width_pos
  unfold Program.point Program.pivot
  omega

omit [NeZero g] in
theorem path_offset_fit (c : Template α (D).spacing) (i : Fin k) :
    B.offsets c i ≤ (P).E.scale.restartLength := by
  change B.offsets c i ≤ B.restart
  have h := (B.offset_actual c i).2.2.2.2
  have hn := B.restart_positive
  omega

end StarHeight.Params.EarlyScales.Concrete
