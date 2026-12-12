module

public import StarHeight.ParamsFinish
public import StarHeight.DeepIndexSelect
public import StarHeight.DeepFollowingCover
public import StarHeight.DeepPickedUninterrupted

@[expose] public section

namespace StarHeight.Params.EarlyScales.Concrete.Valid

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers RightRegular
open EpisodeTerminal DeepHead DeepTracking DeepStop DeepLanguage DeepFilter EarlyPlan
open scoped Classical Computability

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
local notation "J" => EarlyPlan.Join α M g K r

set_option maxHeartbeats 1600000 in
/-- If a required deep sender continues up to the skipped word's end,
one of the copies yields a final factor with an empty outgoing promise. -/
theorem uninterrupted_cover {f : ℤ → α} {s e : ℤ} {left : J}
    (v : ShortStream α (D).spacing) (m : S.Address) (hm : |m.delta| ≤ S.margin)
    (hs : (P).run.Reach f s) (he : (P).run.Reach f e) (hse : s < e)
    (hPure : AgreesOn f v.val ((P).E.center s) e)
    (hLeft : Program.promised X f e s left.2)
    (hSend : ∀ i, S.messageCode i = m → (X).SendAt f v.val s
      ((data (P).E f v.val s ((P).contactOrigin f s)).base+B.offsets v.template i) left.1 i) :
    ∃ right : J, right.2 = [] ∧ Nonempty (Program.DeepCover X f s e left right true) := by
  let A := (P).E
  let base := (data A f v.val s ((P).contactOrigin f s)).base
  let G := B.trackingDistance
  let off := B.offsets v.template
  let cut := fun i => base+off i
  have H : A.Bounds := (P).geometry.bounds
  have hN : A.scale.restartLength = B.restart := rfl
  have hWidth : A.scale.width = π := B.width_eq
  have hG : G = 21*π := rfl
  have hπ : 0 < π := by have := B.ell_pos; positivity
  have hBig := B.restart_large
  have hPos := B.restart_positive
  have hStop : A.scale.stop = B.restart-12*π := by unfold EpisodeEndpoint.Scale.stop; rw [hN,hWidth]
  have hWhole : Boundaries A f s e := Boundaries.drop_prefix H (P).long he hs hse.le
  have hOff (i : Fin S.messageCount) : ((X).positions v.val).offset i = off i := B.streamFields_offset v i
  let F₀ := B.frontLaw V.hE V.index V.β' V.F V.σ (B.earlyAllow B.trackingTolerance)
    (fun _ _ _ h => B.earlyAllow_reject _ h)
  let L := B.pathSetup V.index V.β' V.F V.σ V.hE
  have hGfit := B.path_tracking V.index V.β' V.F V.σ
  have hStd (i : Fin S.messageCount) (hi : S.messageCode i = m) (n : ℕ) (hn : 0 < n)
      (horizon : base+(n:ℤ)*A.scale.restartLength+A.scale.stop ≤ e) :
      StandardHead A f v.val (base+(n:ℤ)*A.scale.restartLength) := by
    have hS := (hSend i hi).2.2.2.1
    have hCast : A.scale.restartLength = (B.restart.toNat:ℤ) := (P).length
    rw [hCast]
    apply L.standard F₀ hGfit hS n hn
    intro a ha ha'
    apply hPure a ha
    change a < base+(n:ℤ)*(B.restart.toNat : ℤ)+40*A.scale.width at ha'
    rw [←hCast,hN,hWidth] at ha'
    rw [hN,hStop] at horizon
    omega
  obtain ⟨C₁,hCard,_,hCopy⟩ := S.active_message_copies m hm
  obtain ⟨i₀,hi₀⟩ : C₁.Nonempty := Finset.card_pos.mp (by rw [hCard]; unfold copiesPerMessage; omega)
  obtain ⟨n,_,hGrid⟩ := grid_at_wordEnd_horizon H (hSend i₀ (hCopy i₀ hi₀)).2.2.2.1
    (P).long hWhole hse hPure (hStd i₀ (hCopy i₀ hi₀))
  obtain ⟨i,hi,hCopy',hWide⟩ := B.choose_uninterrupted_index V.hE v m hm base
    ⟨n,hGrid⟩ (by change 0 ≤ G; rw [hG]; omega)
  have hSender := hSend i hCopy'
  obtain ⟨hEarly,hLast,hSize⟩ := V.deep_send_extent v hs he hse hSender
  have hOffset := (B.offset_actual v.template i).2.2.2
  change 28*B.restart < 100*off i ∧ 100*off i < 30*B.restart at hOffset
  have hRoom := B.deepSendRoom V.index V.β' V.F V.σ V.β V.hE hSender
  have hBound := B.center_offset_bounds.2
  have hCenter : A.center s ≤ cut i := by
    change s+B.clocks.lag+(D).offset α ≤ cut i
    change s+B.frontHead+6*S.margin ≤ cut i at hRoom
    have := S.margin_pos
    omega
  have hInput := Program.promised_prefix_of_long_send X hEarly.le hLast hSize hLeft
  have hEll : (X).scales.ell ∣ (X).scales.N := by
    change (B.ell:ℤ) ∣ B.restart
    have hN' : ((2:ℤ)^r*B.ell) ∣ B.restart := by exact_mod_cast B.restart_modulus
    exact (dvd_mul_left _ _).trans hN'
  have hLegal (n : ℕ) : (X).legal v.val (cut i+(n:ℤ)*(X).padLength) := by
    have hDiv : (v.template.period : ℤ) ∣ (n:ℤ)*B.restart :=
      (B.template_period_dvd_restart _).trans (dvd_mul_left _ _)
    change B.phases.Legal v.val (cut i+(n:ℤ)*(B.restart.toNat:ℤ))
    rw [B.restart_cast]
    apply (B.phases.legal_add_period v _ _ hDiv).mpr
    have h := hSender.2.2.2.1.legal_cut
    change B.phases.Legal v.val (base+((X).positions v.val).offset i) at h
    rwa [hOff] at h
  have hLimit : A.scale.restartLength ≤ ((X).limit : ℤ) := by
    change B.restart ≤ ((3*B.restart).toNat:ℤ)
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  apply (P).picked_uninterrupted_cover X V.mail S.messageCode (i := i) rfl rfl (P).length rfl
    hEll (B.clocks.final.clock_of_dvd B.restart_clock) H (by change 0 < G; rw [hG]; omega) hLimit
    (by rw [hOff]; omega) (by rw [hOff]; change off i+G < B.restart; omega)
    (fun w t => by
      have h := B.phases.legal_shift w t t
      rw [sub_self] at h
      exact h.symm) hCenter hSender hEarly hs he hse hPure hInput (hStd i hCopy') hLegal
  change Decodes B.deepScales A.clock A.badClock (B.streamFields v.val) S.indices S.positions
    (cut i) (wideObservation e S.compensationLimit) i
  rw [B.streamFields_of_short v]
  exact hWide

end StarHeight.Params.EarlyScales.Concrete.Valid
