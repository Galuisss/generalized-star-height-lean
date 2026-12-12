module

public import StarHeight.ParamsOuterReads
public import StarHeight.ParamsTerminalLayout

/-! The terminal searches and adjustment seed are visible after every cut. -/

@[expose] public section

open OAI.GeneralizedStarHeight
open StarHeight.EpisodeOuter StarHeight.EpisodeTerminal
open scoped Classical

namespace StarHeight.Params

variable {α V : Type*} [Fintype α] [AddCommGroup V] {g : ℕ}

noncomputable def PlacedOuter.terminalSizes (P : PlacedOuter α g) (Be : ℕ) (hBe : 0 < Be) :
    TerminalSizes :=
  ⟨Be,hBe,P.placement.scales.H,P.placement.scales.H_nonneg,
    P.lastOffset,P.lastOffset_nonneg,(P.placement.scales.extra α).spacing,
    P.placement.scales.monoidCard,P.lastOffset,P.lastOffset_nonneg⟩

namespace TerminalSizes

variable (C : TerminalSizes)
variable (A : Normalization α C.spacing) (hmod : A.endpointMod = C.Be)
  (lag ell N : ℤ) (clock : ℤ →+ V) (W : Set V)
  (fault : (ℤ → α) → ℤ → Prop) (adjust : (ℤ → α) → (ℤ → α) → ℤ)

local notation "E" => C.withoutContacts α A hmod lag ell N clock W fault adjust

theorem head_visible {s l b : ℤ}
    (hl : l ≤ s + lag + C.outerHead + C.span)
    (hb : s + lag + C.head α ≤ b) : (E).HeadVisible s l b := by
  have hs : 0 ≤ C.searchWidth := C.width_nonneg
  have hG := C.H_nonneg
  have hW := C.span_nonneg
  have hrad := (Int.natCast_nonneg _).trans (C.rule α).radius_ge
  have hlen : 0 ≤ (C.adjustLength : ℤ) := by positivity
  have hseed : 0 ≤ (C.seedLength : ℤ) := by positivity
  have hAux : 0 ≤ C.auxiliary := by unfold auxiliary; omega
  have hBound : (C.spacing : ℤ) + ((C.Be : ℤ)-1)*C.slope ≤ C.searchWidth := by
    unfold searchWidth
    omega
  refine ⟨C.terminal_before_head α hl rfl hb,?_ ,?_⟩
  · change l ≤ s+lag+C.offset α-((C.spacing : ℤ)+((C.Be : ℤ)-1)*C.slope)+C.auxiliary
    unfold offset
    omega
  · change s+lag+C.offset α+((C.spacing : ℤ)+((C.Be : ℤ)-1)*C.slope)+C.auxiliary+C.adjustLength ≤ b
    unfold head at hb
    omega

theorem terminal_visible {s l b : ℤ}
    (hl : l ≤ s + lag + C.outerHead + C.span)
    (hb : s + lag + C.head α ≤ b)
    (hend : s + (N - 12 * ((C.Be : ℤ)*ell)) + C.adjustLength ≤ b) :
    (E).Visible s l b := by
  have h := C.head_visible A hmod lag ell N clock W fault adjust hl hb
  exact ⟨h.search,h.aux_left,h.aux_right,hend⟩

theorem displaced_search_visible {s l b t v : ℤ}
    (hl : l ≤ s + lag + C.outerHead)
    (hb : s + lag + C.head α ≤ b)
    (ht : |t-s| ≤ 2*C.H) (hv : |v| ≤ C.span) :
    (E).searches.Visible l b ((E).center t+v) := by
  have hS := C.width_nonneg
  have hH := C.H_nonneg
  have hW := C.span_nonneg
  have hrad := (Int.natCast_nonneg _).trans (C.rule α).radius_ge
  have hAdj : 0 ≤ (C.adjustLength : ℤ) := by positivity
  have hK : 0 ≤ (C.seedLength : ℤ) := by positivity
  have hAux : 0 ≤ C.auxiliary := by unfold auxiliary; omega
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  obtain ⟨h₃,h₄⟩ := abs_le.mp hv
  change l ≤ t+lag+C.offset α+v-C.searchWidth-(C.rule α).r ∧
    t+lag+C.offset α+v+C.searchWidth+(C.rule α).r ≤ b ∧
    l ≤ t+lag+C.offset α+v ∧ t+lag+C.offset α+v+C.seedLength ≤ b
  unfold head at hb
  unfold offset at hb ⊢
  omega

theorem spacing_large : 5*C.H+1 < (C.spacing : ℤ) := by
  rw [C.spacing_eq]
  have hH := C.H_nonneg
  have hw := C.span_nonneg
  have hprod : 0 ≤ (C.Be : ℤ)*C.slope := by have := C.slope_pos; positivity
  have hprev : 0 ≤ (C.previous : ℤ) := by positivity
  omega

theorem overlap : (C.spacing : ℤ)^2 + C.span ≤ C.seedLength := by
  have hEq := C.spacing_eq
  have hH := C.H_nonneg
  have hw := C.span_nonneg
  have hprod : 0 ≤ (C.Be : ℤ)*C.slope := by have := C.slope_pos; positivity
  have hprev : 0 ≤ (C.previous : ℤ) := by positivity
  have hd : C.span ≤ (C.spacing : ℤ) := by omega
  have hd' : (1 : ℤ) ≤ C.spacing := by exact_mod_cast (show 1 ≤ C.spacing by have := C.spacing_ge; omega)
  have hs : (C.spacing : ℤ) ≤ (C.spacing : ℤ)^2 := by
    rw [pow_two]
    exact le_mul_of_one_le_right (by positivity) hd'
  unfold seedLength
  push_cast
  omega

theorem narrow_slope : ((C.Be : ℤ)-1)*C.slope ≤ 2*C.spacing := by
  have hEq := C.spacing_eq
  have hH := C.H_nonneg
  have hw := C.span_nonneg
  have hS := C.slope_pos
  have hprod : 0 ≤ (C.Be : ℤ)*C.slope := by positivity
  have hprev : 0 ≤ (C.previous : ℤ) := by positivity
  rw [sub_mul,one_mul]
  omega

theorem outerHead_le_head : C.outerHead ≤ C.head α := by
  unfold head offset
  have := C.H_nonneg
  have := C.span_nonneg
  have := C.width_nonneg
  have hR := (Int.natCast_nonneg _).trans (C.rule α).radius_ge
  have hAdj : 0 ≤ (C.adjustLength : ℤ) := by positivity
  have hSeed : 0 ≤ (C.seedLength : ℤ) := by positivity
  have hAux : 0 ≤ C.auxiliary := by unfold auxiliary; omega
  omega

end TerminalSizes

namespace PlacedOuter

variable (P : PlacedOuter α g)

local notation "C" => P.placement
local notation "Q" => P.placement.scales
local notation "S" => P.sources

noncomputable def referenceBands : ReferenceBands α :=
  ⟨(Q).dA,(Q).leftSeed,((Q).extra α).spacing,(Q).extraSeed α,
    (Q).leftRule α,(Q).extraRule α,(S).references.leftSource.center,
    (S).references.rightSource.center,(S).references.rightWidth,(S).references.rightSlope,
    (S).references.rightSpan,by
      change 0 ≤ (Q).rightSlope α
      unfold OuterScales.rightSlope
      linarith [(Q).H_nonneg,(Q).rightSpan_nonneg α],(Q).rightSpan_nonneg α⟩

theorem referenceBands_eq (v : ℤ → α) : P.referenceBands.refs v = (S).references.references v := rfl

theorem extra_large : 5*(Q).H+1 < ((Q).extra α).spacing := by
  have h := ((Q).extra α).spacing_eq
  have hH := (Q).H_nonneg
  have hspan := ((Q).extra α).span_nonneg
  have hp := ((Q).extra α).leftMax_nonneg
  have hpre : (0 : ℤ) ≤ ((Q).extra α).preliminary := by positivity
  change _ = 10*(((Q).extra α).leftMax+(Q).H+((Q).extra α).span+((Q).extra α).preliminary+1)+1 at h
  omega

def localFault (v : ℤ → α) (t : ℤ) : Prop :=
  EpisodeLocal.Fault ((S).references.references v) (fun j => ((S).ordinary j).window v)
    ((S).extra.window v) (Q).B t

theorem localFault_absent_of_short {v : ℤ → α} (h : DeepCross.ShortPeriod (Q).ordinary.spacing v) (t : ℤ) :
    ¬ P.localFault v t := by
  have hlt : (Q).ordinary.spacing ≤ ((Q).extra α).spacing := by
    have h₁ := (Q).ordinary.spacing_eq
    have h₂ := ((Q).extra α).spacing_eq
    have he1 : ((Q).extra α).leftMax = (Q).ordinary.leftMax := rfl
    have he2 : ((Q).extra α).span = (Q).ordinary.span := rfl
    have he3 : ((Q).extra α).H = (Q).ordinary.H := rfl
    have he4 : (Q).ordinary.preliminary = (Q).preliminary := rfl
    rw [he1,he2,he3] at h₂
    rw [he4] at h₁
    have hh := (Q).rightSpan_nonneg α
    have hs : 0 ≤ (Q).rightSlope α := P.referenceBands.slope_nonneg
    have hb : 0 ≤ ((Q).B : ℤ)*(Q).rightSlope α := by positivity
    have natd : (0 : ℤ) ≤ (Q).dA := by positivity
    have he : (((Q).extra α).preliminary : ℤ) =
        ((Q).B : ℤ)*(Q).rightSlope α+(Q).rightSpan α+(Q).dA+(Q).preliminary+1 := by
      unfold OuterScales.extra
      exact Int.toNat_of_nonneg (by positivity)
    rw [he] at h₂
    omega
  obtain ⟨p,hp,hpd,hper⟩ := h
  have H₁ : preliminaryMarkers (Q).dA (Q).leftSeed v = ∅ :=
    preliminaryMarkers_absent_of_short ⟨p,hp,by unfold OuterScales.dA; omega,hper⟩
  have H₂ : preliminaryMarkers ((Q).extra α).spacing ((Q).extraSeed α) v = ∅ :=
    preliminaryMarkers_absent_of_short ⟨p,hp,hpd.trans_le hlt,hper⟩
  have hleft : (((S).references.references v).leftMarkers) = ∅ := H₁
  have hright : (((S).references.references v).rightMarkers) = ∅ := H₂
  have hL (z : ℤ) : ((S).references.references v).left z = none := by
    unfold EpisodeLocal.References.left
    rw [hleft]
    exact MarkerSearch.search_none.mpr (by simp)
  have hR (z : ℤ) : ((S).references.references v).right (Q).B z = none := by
    unfold EpisodeLocal.References.right
    rw [hright]
    have hB : (0 : ℤ) < (Q).B := by exact_mod_cast (Q).B_pos
    exact (EndSearch.search_none hB P.referenceBands.slope_nonneg).mpr (by simp [EndSearch.Eligible])
  unfold localFault EpisodeLocal.Fault
  rw [EpisodeLocal.References.select,hL,hR]
  refine not_or.mpr ⟨?_,by simp⟩
  rintro ⟨a,ha,hspan,hn⟩
  apply hn
  have hl := hR t
  have hr := hR (t+a)
  unfold EpisodeLocal.References.right at hl hr
  rw [show t+((S).references.references v).rightCenter+a =
    t+a+((S).references.references v).rightCenter by ring, hl, hr]

end PlacedOuter

end StarHeight.Params
