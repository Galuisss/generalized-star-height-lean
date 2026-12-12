module

public import StarHeight.ParamsEarlyLaw
public import StarHeight.DeepConcreteVerify
public import StarHeight.DeepPromise

/-! The physical early and deep tests give the joint separation law. -/

@[expose] public section

open OAI.GeneralizedStarHeight LocalMarkers WordIntervals RightRegular
open StarHeight.EarlyPlan StarHeight.EpisodeTerminal StarHeight.EpisodeOuter
open StarHeight.DeepLanguage StarHeight.DeepPhysicalSeparation
open scoped Computability Classical

namespace StarHeight.Params.EarlyScales.Concrete

variable {α M : Type*} [Fintype α] [Nonempty α] [Monoid M] [Fintype M]
  {g K r : ℕ} [NeZero g]
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j}
  {T : FreeMonoid α →* M} {E : ℤ} (B : Concrete S S.clockCorrection T E)
  (hIndex : ∀ a, j a = a.2.1.j)
  (β : EarlyState.Shift M (EarlyState.Space M) (ZMod 2) g)
  (F : (ℤ → α) → ℤ → EarlyState.Frame M) (σ : List α → V M)
  (βₒ : (Fin g → Entry M) → V M)

local notation "P" => B.program hIndex β F σ
local notation "X" => B.tests hIndex β F σ βₒ
local notation "A" => B.earlyAllow B.trackingTolerance
local notation "Sizes" => B.clocks.terminalSizes
local notation "π" => ((2:ℤ)^r*B.ell)

set_option maxHeartbeats 1100000 in
theorem separation (hE : 0 ≤ E) (HC : (X).Covariant) (HL : (X).Local)
    {f : ℤ → α} {e : ℤ} (hEnd : (P).run.Reach f e) :
    (P).Separation (A) (X).transmission f e := by
  let H : (P).FrontLaw (X).legal (A) B.trackingDistance B.trackingTolerance B.clocks.final.period :=
    B.frontLaw hE hIndex β F σ (A) (fun _ _ _ h => B.earlyAllow_reject _ h)
  let U : Program.FrontSetup (T := (X)) H := ⟨rfl,rfl,rfl,rfl,rfl,HC,HL⟩
  have hN : (X).terminal.scale.restartLength = (X).padLength := B.restart_cast.symm
  have hg : 0 ≤ (X).scales.G := by
    change 0 ≤ 21*π
    have := B.ell_pos
    positivity
  have hFit : 2*((X).terminal.adjustLength : ℤ) ≤ (X).padLength := by
    have hl := B.restart_large
    have hπ : 0 < π := by have := B.ell_pos; positivity
    have h := B.adjust_room
    have hm := S.margin_pos
    have hCast := B.restart_cast
    change 2*((Sizes).adjustLength : ℤ) ≤ (B.restart.toNat : ℤ)
    omega
  have hSq : S.periodFloor ^ 2 ≤ S.rejectBound α := by
    have h := S.rejectBound_seed (α := α)
    have hp := S.earlyEnd_nonneg
    have hs : (S.periodFloor : ℤ)^2 ≤ (S.rejectBound α : ℤ) := by omega
    exact_mod_cast hs
  apply Program.FrontSetup.separated H U hEnd
  exact from_deep_veto (J := S.indices) (T := B.referenceFields) (M₀ := S.rejectBound α)
    (D := B.trackingTolerance) (one := S.rejects) (preliminary := S.rejectBound α)
    (P) (X) HC HL rfl hN hg hFit H.covariant hSq hEnd
    (fun s k a v i h => (B.plans_of_send hIndex β F σ βₒ hE h).1)
    (by
      intro v k hv hk n
      let w : ShortStream α (Sizes).spacing := ⟨v,hv⟩
      change B.phases.Legal v (k+(n:ℤ)*B.restart)
      exact (B.phases.legal_add_period w k _
        ((B.template_period_dvd_restart w.template).mul_left (n:ℤ))).mpr hk)
    (by
      intro l v hv
      let w : ShortStream α (Sizes).spacing := ⟨v,hv.1⟩
      by_cases hSmall : DeepCross.ShortPeriod S.periodFloor v
      · exact .inl hSmall
      · right
        intro he
        have hLarge : S.periodFloor ≤ w.template.period :=
          le_of_not_gt fun h => hSmall ((shortPeriod_iff_template w).mpr h)
        have hReject := S.rejects_of_legal B.phases B.legal_reject w hLarge hv
        exact (S.rejects_congr he).mpr hReject)
    (fun s k a v i h => (B.plans_of_send hIndex β F σ βₒ hE h).2.choose)
    (by
      intro v i hv
      obtain ⟨p,hp,hd,hPer⟩ := hv
      let w : ShortStream α (Sizes).spacing := ⟨v,p,hp,hd.trans_le B.floor_le_terminal,hPer⟩
      change (B.streamFields v).offset i ≡ B.referenceFields.offset i [ZMOD (P).E.scale.width]
      have hWidth : (P).E.scale.width = π := B.width_eq
      rw [hWidth]
      exact B.streamFields_same_width w ⟨p,hp,hd,hPer⟩ i)

omit [Nonempty α] in
theorem deepPromise (f : ℤ → α) (e : ℤ) :
    ∀ s b (left right : EarlyPlan.Join α M g K r) final
      (_ : Program.DeepFactor (X) f s b left right final),
    right.2 <+: piece f b e → (right.2 ≠ [] → right.2.length = (X).promiseMin) →
    Program.promised (X) f e b right.2 := by
  intro _ _ _ _ _ _ hPre hSize
  exact Program.promised_of_prefix (X) hPre hSize

end StarHeight.Params.EarlyScales.Concrete
