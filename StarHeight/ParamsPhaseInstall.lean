module

public import StarHeight.ParamsEarly
public import StarHeight.ParamsOuterFault

/-! Install the legal phases for the actual outer fault predicate. -/

@[expose] public section

open OAI.GeneralizedStarHeight
open scoped Classical

namespace StarHeight.Params.EarlyScales

variable {E α : Type*} [Fintype E] [Fintype α] {K r g m : ℕ}
  {C : EpisodeCompetition.Compact E K r} {j : E → Fin g}

variable (A : EarlyScales C g m j) (P : PlacedOuter α g)

theorem exists_phases (hH : A.margin ≤ P.placement.scales.H)
    (hB : P.placement.scales.H < (P.placement.scales.B : ℤ)) :
    ∃ F : TemplatePhases α (P.terminalSizes (2^r) (by positivity)).spacing A.periodFloor (2^r),
      (∀ c, A.periodFloor ≤ c.period → ∀ θ ∈ F.legal c,
        A.rejects c.representative.val θ) ∧
      (∀ c, A.periodFloor ≤ c.period → ∀ θ ∈ F.legal c, ∀ a ∈ A.positions,
        ¬ (F.standard c).isStandard (θ-a)) ∧
      (∀ c, A.periodFloor ≤ c.period → ∀ θ ∈ F.legal c, ∀ t ∈ PhaseChecks A.positions (F.trial c),
        ¬ P.localFault c.representative.val (θ-F.trial c+t)) ∧
      ∀ c, c.period < A.periodFloor → F.trial c = 0 ∧ (F.standard c).all = true := by
  have hell : 0 < (2:ℕ)^r := by positivity
  let d := (P.terminalSizes (2^r) hell).spacing
  have hi : Nonempty (Fin A.trials) := ⟨⟨0, by have := A.trials_large; omega⟩⟩
  obtain ⟨i⟩ := hi
  have hseed : A.periodFloor^2+1 ≤ A.firstSeed := by
    unfold firstSeed
    omega
  have hsrc := P.placement
  have hb : (0 : ℤ) < P.placement.scales.B := by exact_mod_cast P.placement.scales.B_pos
  obtain ⟨F,hR,he,hF,hS⟩ := exists_templatePhases (d := d) A.menu A.positions A.floor_large
    hseed hell A.trials_large A.copies_large A.menu_room P.localFault
    (fun c x u t => fault_budget_on_menu A.menu u g
      (P.sources.references.references c.representative.val)
      (fun p => (P.sources.ordinary p).window c.representative.val)
      (P.sources.extra.window c.representative.val) hb P.placement.scales.H_nonneg
      (P.placement.reference_spacing α g c.representative.val)
      (fun p => P.placement.ordinary_window_spacing α g p c.representative.val)
      (P.placement.extra_window_spacing α g c.representative.val)
      (fun k => ⟨(A.menu_bounds (u,k)).1,(A.menu_bounds (u,k)).2.trans hH⟩)
      hB C.hp.le i t) C.hp.le
  refine ⟨F,?_ ,he,hF,hS⟩
  intro c hc x hx
  obtain ⟨u,v,h⟩ := hR c hc x hx
  exact ⟨(u,v),h⟩

end StarHeight.Params.EarlyScales
