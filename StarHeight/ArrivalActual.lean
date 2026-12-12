module

public import StarHeight.ArrivalWindow

/-! Finite reading laws for the actual normalization, advanced vote,
and correction associated to a completed template. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program
open OAI.GeneralizedStarHeight WordIntervals LocalMarkers RightRegular
open EpisodeTerminal EpisodeTerminal.Parameters EarlyState EpisodeOuter DeepStop
open Params DeepLocal
open scoped Classical

variable {α W M : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N h l Z : ℕ} [NeZero l]
  (P : Program α W M g K r d N) (Q : Normalization α P.E.searches.d)
  (S : Sources α l Z) (C : ClockTests (Tag M l Z) W) (β : (Fin l → Entry M) → V M)

local notation "A" => (S.plan P.T P.E)
local notation "B" => (P.advancedMail (h := h) Q S C β)

theorem arrival_actual (H : P.FrameWindows S)
    (hF : P.F = frame A P.T P.E C β P.contactOrigin)
    (hslot : P.S.positions.Nonempty)
    (hsize : 100*P.E.scale.width ≤ P.E.scale.restartLength)
    (hadj : (P.E.adjustLength:ℤ) ≤ P.E.scale.width)
    (hhead : ∀ f f' s b, s+P.E.scale.restartLength-11*P.E.scale.width ≤ b →
      AgreesOn f f' s b → HeadWindow P.E f f' s s b) : P.ArrivalWindow B := by
  refine ⟨hsize,hadj,H.early.trans_le H.early_le,?_,?_,?_⟩
  · exact fun _ _ _ mem hs he => P.localTerm_congr_skipped S C β H hF hslot hs he mem
  · intro f f' v k t b q hb hk he
    have hB : P.E.Bounds := P.geometry.bounds
    have hπ := hB.width_pos
    have hcomp : AgreesOn (complete f v q) (complete f' v q) t b := complete_window hk he
    have hh := hhead _ _ _ _ hb hcomp
    have hstop : t+P.E.scale.width+P.E.scale.stop ≤ b := by unfold EpisodeEndpoint.Scale.stop;omega
    have hvis : P.E.Visible t t b := ⟨hh.visible.search,hh.visible.aux_left,hh.visible.aux_right,
      by unfold EpisodeEndpoint.Scale.stop;omega⟩
    have hr := P.E.evaluate_congr hB hvis hstop hcomp hh.head hh.contact
    have hl := P.E.length_bounds hB (complete f v q) t
    apply completedCorrection_congr (S := S) H.modulus hk he (H.outer_comp t b hb) hr
    · exact H.anchors _ _ (by unfold tailWidth;omega)
    · unfold tailWidth;omega
    · unfold tailWidth;omega
    · omega
  · intro head f f' v k t b q hk hb he
    exact P.decodeAdvanced_local Q head hk hb he

end StarHeight.EarlyPlan.Program
