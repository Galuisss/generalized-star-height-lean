module

public import StarHeight.ParamsPhaseInstall
public import StarHeight.EarlyPlan

/-! Install the three witnessed marker intervals used by the early contest. -/

@[expose] public section

open OAI.GeneralizedStarHeight LocalMarkers
open StarHeight.EpisodeTerminal StarHeight.EarlyPlan
open scoped Classical

namespace StarHeight.Params

variable {α V M : Type*} [Fintype α] [Fintype M] [AddCommGroup V] {g K r : ℕ}

namespace PlacedOuter

variable (P : PlacedOuter α g)
local notation "C" => P.placement
local notation "Q" => P.placement.scales
local notation "R" => P.referenceBands
local notation "e" => P.placement.scales.extent α

theorem first_band_bounds (lag : ℤ) :
    lag ≤ ((R).first lag).left - ((R).first lag).rule.r ∧
      ((R).first lag).right+((R).first lag).rule.r ≤ lag+P.lastOffset := by
  have he := (Q).leftExtent_le α
  have h₁ := P.roleCenter_ge .left
  have h₂ := P.roleCenter_le .left
  change (C).gap ≤ (C).leftCenter at h₁
  change (C).leftCenter ≤ (C).extraCenter g at h₂
  have hp : 0 ≤ (Q).leftRole.padding := by have := (Q).leftRole.radius_nonneg; unfold PeriodicRoleSizes.padding; positivity
  have hs : 0 ≤ (Q).leftRole.span := by unfold PeriodicRoleSizes.span; positivity
  have hG := P.gap_large
  have he₀ := (Q).extent_nonneg α
  unfold OuterScales.leftExtent at he
  change lag ≤ lag+(C).leftCenter-(Q).dA-((Q).leftRule α).r ∧
    lag+(C).leftCenter+(Q).dA+((Q).leftRule α).r ≤ lag+P.lastOffset
  unfold lastOffset
  omega

theorem last_band_bounds (lag : ℤ) :
    lag ≤ ((R).last lag (Q).B).left-((R).last lag (Q).B).rule.r ∧
      ((R).last lag (Q).B).right+((R).last lag (Q).B).rule.r ≤ lag+P.lastOffset := by
  let X := (Q).extra α
  let Y := (Q).extraRole α
  let a := X.right Y.extension ((Q).B-1 : ℤ)
  have ha : 0 ≤ a := by
    have hB : (1 : ℤ) ≤ (Q).B := by exact_mod_cast (Q).B_pos
    have ht := X.right_ge_base Y.extension (u := ((Q).B-1 : ℤ)) (by omega)
    have hh := X.right_base_large
    have hL := X.leftMax_nonneg
    have hd : 0 ≤ (X.spacing : ℤ) := by positivity
    change 0 ≤ X.right Y.extension ((Q).B-1 : ℤ)
    omega
  have he := (Q).extraExtent_le α
  have hz : 0 ≤ Y.extension := by
    have := Y.radius_nonneg
    unfold PeriodicRoleSizes.extension PeriodicRoleSizes.padding PeriodicRoleSizes.span
    positivity
  have hw : 0 ≤ (Q).mainSpan := by unfold OuterScales.mainSpan; positivity
  have hG := P.gap_large
  have he₀ := (Q).extent_nonneg α
  have hcenter := P.roleCenter_ge .extra
  change (C).gap ≤ (C).extraCenter g at hcenter
  change a+((Q).extraRule α).r+Y.extension+X.spacing+
    ((Q).B-1 : ℤ)*(Q).rightSlope α+(Q).rightSpan α+(Q).mainSpan ≤ e at he
  change lag ≤ lag+((C).extraCenter g+a/2) -
      (X.spacing+a/2+((Q).B-1 : ℤ)*(Q).rightSlope α+(Q).rightSpan α)-((Q).extraRule α).r ∧
    lag+((C).extraCenter g+a/2) +
      (X.spacing+a/2+((Q).B-1 : ℤ)*(Q).rightSlope α+(Q).rightSpan α)+((Q).extraRule α).r ≤ lag+P.lastOffset
  unfold lastOffset
  omega

end PlacedOuter

namespace EarlyScales

variable {C₀ : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  (S : EarlyScales C₀ g (Fintype.card M) j) (P : PlacedOuter α g)

noncomputable def scheme (A : EpisodeTerminal.Parameters α V) : Scheme α M g K r :=
  ⟨C₀,EpisodeCompetition.Compact.translate j S.width,
    P.referenceBands.bands A P.placement.scales.B,S.margin,S.margin_pos.le,
    fun _ hx _ hy => S.positions_diameter hx hy⟩

theorem scheme_positions (A : EpisodeTerminal.Parameters α V) :
    (S.scheme P A).positions = S.positions := rfl

variable (hB : 0 < (2:ℕ)^r)
  (Nrm : Normalization α (P.terminalSizes (2^r) hB).spacing)
  (hmod : Nrm.endpointMod = 2^r)
  (ell N : ℤ) (clock : ℤ →+ V) (W : Set V) (adjust : (ℤ → α) → (ℤ → α) → ℤ)

local notation "C" => P.placement
local notation "Q" => P.placement.scales
local notation "D" => P.terminalSizes (2^r) hB
local notation "E" => TerminalSizes.withoutContacts (P.terminalSizes (2^r) hB) α Nrm hmod P.placement.lag ell N clock W P.localFault adjust

set_option maxHeartbeats 1200000 in
theorem scheme_visible {s l b : ℤ} (hH : S.margin = (Q).H)
    (hl : l+6*(Q).H+1 ≤ s+(C).lag)
    (hb : s+(C).lag+(D).head α ≤ b) : (S.scheme P (E)).Visible (E) s l b := by
  have hH₀ := (Q).H_nonneg
  have hW := P.lastOffset_nonneg
  have hSpan := (D).span_nonneg
  have hOuter := (D).outerHead_nonneg
  have hRad := (Int.natCast_nonneg _).trans ((D).rule α).radius_ge
  have hWidth := (D).width_nonneg
  have hAdj : 0 ≤ ((D).adjustLength : ℤ) := by positivity
  have hSeed : 0 ≤ ((D).seedLength : ℤ) := by positivity
  have hAux : 0 ≤ (D).auxiliary := by unfold TerminalSizes.auxiliary; omega
  have hBound : ((D).spacing : ℤ)+(((D).Be : ℤ)-1)*(D).slope ≤ (D).searchWidth := by
    unfold TerminalSizes.searchWidth
    omega
  have hHead : P.lastOffset+3*(Q).H ≤ (D).head α := by
    unfold TerminalSizes.head TerminalSizes.offset
    change P.lastOffset+3*(Q).H ≤ P.lastOffset+2*(D).span+10*(D).H+
      (D).searchWidth+((D).rule α).r+1+(D).searchWidth+((D).rule α).r+(D).auxiliary+
      (D).adjustLength+(D).seedLength+(D).span+10*(D).H+1
    change 0 ≤ (Q).H at hH₀
    have hh : (D).H = (Q).H := rfl
    rw [hh]
    omega
  refine ⟨?_ ,?_ ,?_ ,?_⟩
  · intro t ht v hv
    apply (D).displaced_search_visible Nrm hmod (C).lag ell N clock W P.localFault adjust
    · change l ≤ s+(C).lag+P.lastOffset
      omega
    · exact hb
    · change |t-s| ≤ 2*S.margin at ht
      change |t-s| ≤ 2*(Q).H
      rwa [←hH]
    · exact hv
  · intro i t ht
    change |t-s| ≤ 2*S.margin at ht
    rw [hH] at ht
    obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
    fin_cases i
    · change Band.Visible (terminalBand (E)) S.margin t l b
      unfold Band.Visible terminalBand
      dsimp only
      rw [Parameters.center,zero_add]
      change l ≤ t+((C).lag+(D).offset α-((D).searchWidth+(D).span))-(4*S.margin+1)-((D).rule α).r ∧
        t+((C).lag+(D).offset α+((D).searchWidth+(D).span))+S.margin+((D).rule α).r ≤ b
      have hb' := hb
      unfold TerminalSizes.head at hb'
      unfold TerminalSizes.offset at hb' ⊢
      rw [hH]
      have hh : (D).H = (Q).H := rfl
      rw [hh] at hb' ⊢
      omega
    · have hh := P.first_band_bounds (C).lag
      change (Band.Visible (P.referenceBands.first (C).lag) S.margin t l b)
      unfold Band.Visible
      rw [hH]
      obtain ⟨h₁,h₂⟩ := hh
      omega
    · have hh := P.last_band_bounds (C).lag
      change (Band.Visible (P.referenceBands.last (C).lag (Q).B) S.margin t l b)
      unfold Band.Visible
      rw [hH]
      obtain ⟨h₁,h₂⟩ := hh
      omega
  · intro t ht
    change |t-s| ≤ S.margin at ht
    rw [hH] at ht
    obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
    change l ≤ t+(C).lag+(D).offset α-((D).spacing+(((D).Be : ℤ)-1)*(D).slope)+(D).auxiliary
    unfold TerminalSizes.offset
    have hh : (D).H = (Q).H := rfl
    rw [hh]
    omega
  · intro t ht
    change |t-s| ≤ S.margin at ht
    rw [hH] at ht
    obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
    change t+(C).lag+(D).offset α+((D).spacing+(((D).Be : ℤ)-1)*(D).slope)+(D).auxiliary+(D).adjustLength ≤ b
    unfold TerminalSizes.head at hb
    have hh : (D).H = (Q).H := rfl
    rw [hh] at hb
    omega

end EarlyScales

end StarHeight.Params
