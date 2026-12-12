module

public import StarHeight.ParamsSchemeGeometry
public import StarHeight.EarlyPhysical

/-! The early receiving windows fit before the actual episode endpoint. -/

@[expose] public section

open OAI.GeneralizedStarHeight LocalMarkers
open StarHeight.EpisodeTerminal StarHeight.EarlyPlan
open scoped Classical

namespace StarHeight.Params.EarlyScales

variable {α M V : Type*} [Fintype α] [Fintype M] [Monoid M] [AddCommGroup V]
  {g K r : ℕ} {C₀ : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  (S : EarlyScales C₀ g (Fintype.card M) j) (P : PlacedOuter α g)
  (hB : 0 < (2:ℕ)^r)
  (Norm : Normalization α (P.terminalSizes (2^r) hB).spacing)
  (hmod : Norm.endpointMod = 2^r)
  (ell N : ℤ) (clock : ℤ →+ V) (W : Set V) (adjust : (ℤ → α) → (ℤ → α) → ℤ)

local notation "C" => P.placement
local notation "Q" => P.placement.scales
local notation "D" => P.terminalSizes (2^r) hB
local notation "A" => TerminalSizes.withoutContacts (P.terminalSizes (2^r) hB) α Norm hmod P.placement.lag ell N clock W P.localFault adjust
local notation "π" => ((2:ℤ)^r*ell)

omit [Monoid M] in
theorem windows_of_numeric (hell : 0 < ell)
    (hH : S.margin = (Q).H) (hI : S.earlyEnd ≤ (C).earlyEnd)
    (hW : (Q).H+Norm.bound ≤ π)
    (hAdj : 2*(Q).H+(D).adjustLength ≤ π)
    (hLag : (C).earlyEnd+8*(Q).H+1 ≤ (C).lag)
    (hRead : (C).lag+(D).head α ≤ N-30*π)
    (hCuts : (C).lag+P.lastOffset ≤ 19*π) :
    let E := (S.scheme P (A)).terminal (A)
    (∀ f s k, k-s ∈ (S.scheme P (A)).positions →
      (S.scheme P (A)).Window (A) s k (E.evaluate f s).ending) ∧
    ∀ f s, s+S.earlyEnd ≤ (E.evaluate f s).ending := by
  dsimp only
  let E := (S.scheme P (A)).terminal (A)
  have hp : 0 < π := by positivity
  have hHn := (Q).H_nonneg
  have hU : 0 ≤ Norm.bound := by have := Norm.lead_nonneg; unfold Normalization.bound; positivity
  have hNorm : Norm.bound ≤ π := by omega
  have hπcast : ((D).Be : ℤ)*ell = π := by
    change ((2^r : ℕ) : ℤ)*ell = _
    push_cast
    rfl
  have hA : (A).Bounds := (D).withoutContacts_bounds α Norm hmod (C).lag ell N clock W P.localFault adjust
    hell (by rwa [hπcast])
  have hBnd : E.Bounds := (S.scheme P (A)).terminal_bounds (A) hA (by
    change S.margin ≤ (D).Be*ell
    rw [hH,hπcast]
    omega)
  have hSpan := P.lastOffset_nonneg
  refine ⟨?_ ,?_⟩
  · intro f s k hk
    let b := (E.evaluate f s).ending
    have hEnd : N-11*π ≤ b-s := by
      have hh := (E.length_bounds hBnd f s).1
      change N-11*((D).Be*ell) ≤ b-s at hh
      rwa [hπcast] at hh
    have hk' := (S.position_room hk).2
    have hk₀ := (S.position_room hk).1
    have hHead : P.lastOffset ≤ (D).head α := (D).outerHead_le_head (α := α)
    change (S.scheme P (A)).Window (A) s k b
    refine ⟨hSpan,?_ ,?_ ,?_⟩
    · intro t ht
      change |t-s| ≤ 2*S.margin at ht
      rw [hH] at ht
      obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
      exact S.scheme_visible P hB Norm hmod ell N clock W adjust hH (by omega) (by omega)
    · intro t ht
      change |t-s| ≤ 2*S.margin at ht
      rw [hH] at ht
      obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
      change t+(N-12*((D).Be*ell))+(D).adjustLength ≤ b
      rw [hπcast]
      omega
    · intro f f' h t ht
      change |t-s| ≤ 4*S.margin at ht
      rw [hH] at ht
      obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
      exact P.localFault_congr (t := t+(C).lag) (by omega) (by omega) h
  · intro f s
    have hh := (E.length_bounds hBnd f s).1
    have hEnd : N-11*π ≤ (E.evaluate f s).ending-s := by
      change N-11*((D).Be*ell) ≤ _ at hh
      rwa [hπcast] at hh
    have hLag₀ := P.lag_large
    have hi := S.earlyEnd_nonneg
    have hN : 0 ≤ N-30*π := by
      have hHead : 0 ≤ (D).head α := by
        unfold TerminalSizes.head TerminalSizes.offset
        have := (D).outerHead_nonneg
        have := (D).span_nonneg
        have := (D).H_nonneg
        have := (D).width_nonneg
        have := (Int.natCast_nonneg _).trans ((D).rule α).radius_ge
        have hAux : 0 ≤ (D).auxiliary := by unfold TerminalSizes.auxiliary; positivity
        positivity
      omega
    change s+S.earlyEnd ≤ (E.evaluate f s).ending
    omega

omit [Monoid M] in
theorem matchBounds_of_numeric (hell : 0 < ell)
    (hH : S.margin = (Q).H) (hover : (Q).H ≤ P.lastOffset)
    (hW : (Q).H+Norm.bound ≤ π) (hRead : (C).lag+(D).head α ≤ N-30*π) :
    (S.scheme P (A)).MatchBounds (A) := by
  have hp : 0 < π := by positivity
  have hHn := (Q).H_nonneg
  have hU : 0 ≤ Norm.bound := by have := Norm.lead_nonneg; unfold Normalization.bound; positivity
  have hNorm : Norm.bound ≤ π := by omega
  have hπcast : ((D).Be : ℤ)*ell = π := by
    change ((2^r : ℕ) : ℤ)*ell = _
    push_cast
    rfl
  have hA : (A).Bounds := (D).withoutContacts_bounds α Norm hmod (C).lag ell N clock W P.localFault adjust
    hell (by rwa [hπcast])
  have hBnd := (S.scheme P (A)).terminal_bounds (A) hA
    (by change S.margin ≤ (D).Be*ell; rw [hH,hπcast]; omega)
  have hOver := (D).overlap
  have hSearch : ((D).spacing : ℤ)+(((D).Be : ℤ)-1)*(D).slope ≤ (D).searchWidth := by
    unfold TerminalSizes.searchWidth
    omega
  have hSeed : (0 : ℤ) ≤ (D).seedLength := by positivity
  have hR := (Int.natCast_nonneg _).trans ((D).rule α).radius_ge
  have hSpan : (D).span = P.lastOffset := rfl
  have hD : (D).H = (Q).H := rfl
  refine ⟨hBnd,(D).narrow_slope,?_ ,?_ ,?_ ,?_⟩
  · change S.margin+Norm.bound ≤ (D).Be*ell
    rwa [hH,hπcast]
  · change ((D).spacing : ℤ)^2+S.margin ≤ (D).seedLength
    rw [hH]
    rw [hSpan] at hOver
    omega
  · change (A).center 0+S.margin ≤ (A).center 0-
      (((D).spacing : ℤ)+(((D).Be : ℤ)-1)*(D).slope)+(D).auxiliary
    rw [hH]
    unfold TerminalSizes.auxiliary
    rw [hSpan]
    omega
  · change S.margin+(0+(C).lag+(D).offset α)+(((D).spacing : ℤ)+(((D).Be : ℤ)-1)*(D).slope)+
      (D).auxiliary+(D).adjustLength ≤ -Norm.bound+N-23*((D).Be*ell)
    rw [hH]
    unfold TerminalSizes.head at hRead
    rw [hD] at hRead
    rw [hπcast]
    have := (D).span_nonneg
    omega

end StarHeight.Params.EarlyScales
