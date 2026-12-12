module

public import StarHeight.ParamsFinish
public import StarHeight.FrameCompletion

@[expose] public section

namespace StarHeight.Params.EarlyScales.Concrete.Valid

open OAI.GeneralizedStarHeight LocalMarkers RightRegular
open EpisodeOuter EpisodeTerminal EarlyPlan EarlyState
open scoped Classical

variable {α M : Type*} [Fintype α] [Nonempty α] [Monoid M] [Fintype M]
  {g K r : ℕ} [NeZero g]
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j} {T : FreeMonoid α →* M} {E : ℤ}
  {B : Concrete S S.clockCorrection T E} (V : B.Valid)

local notation "P" => V.program
local notation "A" => B.clocks.placement.sources
local notation "Q" => B.clocks.normalization B.phases E
local notation "π" => ((2:ℤ)^r*B.ell)

private theorem completion_restart_width : 100*(P).E.scale.width ≤ (P).E.scale.restartLength := by
  have hw : (P).E.scale.width = π := B.width_eq
  rw [hw]
  change 100*π ≤ B.restart
  have h := B.restart_large
  have hp : 0 < π := by have := B.ell_pos; positivity
  omega

theorem contacts : (P).Contacts V.mail :=
  (P).actual_contacts Q A B.clocks.tests V.β V.hF V.frameWindows.early

theorem completion : (P).Completion V.mail := by
  have H := V.frameWindows
  exact (P).actual_completion Q A B.clocks.tests V.β V.hF H.early
    (H.early.trans_le H.early_le) V.completion_restart_width
    (fun _ _ _ _ => B.middle_sigma V.index V.β' V.F V.σ V.hE V.β V.β_diag)
    (fun t => CanonicalEpisodes.Parameters.Visible.mono (P).E.searches (H.terminal_comp t) le_rfl
      (by have := V.width_pos; omega))

end StarHeight.Params.EarlyScales.Concrete.Valid
