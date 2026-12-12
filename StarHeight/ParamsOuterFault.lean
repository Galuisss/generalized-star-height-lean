module

public import StarHeight.ParamsTerminalReads

/-! The local fault test depends only on the scheduled windows. -/

@[expose] public section

open OAI.GeneralizedStarHeight LocalMarkers
open StarHeight.EpisodeOuter StarHeight.EpisodeLocal
open scoped Classical

namespace StarHeight.Params

variable {α : Type*} [Fintype α] {g : ℕ}

namespace PlacedOuter

variable (P : PlacedOuter α g)

local notation "C" => P.placement
local notation "Q" => P.placement.scales
local notation "S" => P.sources
local notation "e" => P.placement.scales.extent α

omit [Fintype α] in
private theorem source_fault_congr (D : SearchSource α) {f f' : ℤ → α} {t u l b : ℤ}
    (hspan : 0 ≤ D.span)
    (hl : l ≤ t+D.center+D.left u-D.span-D.rule.r)
    (hr : t+D.center+D.right u+max D.extension D.span+D.rule.r ≤ b)
    (h : AgreesOn f f' l b) :
    (D.window f).Fault t u ↔ (D.window f').Fault t u := by
  apply MarkerSearch.innerFailure_congr hspan
  intro m hm hm'
  apply D.rule.locality f f' m
  intro i hi hi'
  change t+D.center+D.left u-D.span ≤ m at hm
  change m ≤ t+D.center+D.left u+(D.right u-D.left u)+max D.extension D.span at hm'
  exact h i (by omega) (by omega)

omit [Fintype α] in
private theorem source_fault_translate (D : SearchSource α) (f : ℤ → α) (a t u : ℤ) :
    (D.window (StreamShift.shift f a)).Fault (t+a) u ↔ (D.window f).Fault t u := by
  change MarkerSearch.InnerFailure (D.rule.markers _) (t+a+D.center+D.left u)
    (D.right u-D.left u) D.span D.extension ↔ _
  rw [show t+a+D.center+D.left u=(t+D.center+D.left u)+a by ring]
  exact StreamShift.inner_failure a (StreamShift.markers D.rule f a) _ _ _ _

theorem localFault_translate (f : ℤ → α) (t a : ℤ) :
    P.localFault (StreamShift.shift f a) (t+a) ↔ P.localFault f t := by
  let R := (S).references
  have hB : (0 : ℤ) < (Q).B := by exact_mod_cast (Q).B_pos
  have hSlope := P.referenceBands.slope_nonneg
  have hL := R.left_translate f t a
  have hR := R.right_translate f (Q).B t a hB hSlope
  have hU : (R.references (StreamShift.shift f a)).Unstable (Q).B (t+a) ↔
      (R.references f).Unstable (Q).B t := by
    unfold References.Unstable
    change EndSearch.Unstable (R.rightSource.rule.markers _) (Q).B R.rightSlope R.rightWidth
      (t+a+R.rightSource.center) R.rightSpan ↔ _
    rw [show t+a+R.rightSource.center=t+R.rightSource.center+a by ring]
    exact StreamShift.unstable a (StreamShift.markers R.rightSource.rule f a) hB hSlope _ _ _
  have hs : (R.references (StreamShift.shift f a)).select (Q).B (t+a) =
      ((R.references f).select (Q).B t).map (·+a) := by
    unfold References.select
    rw [hL,hR]
    cases (R.references f).left t <;> rfl
  have hn : (R.references (StreamShift.shift f a)).left (t+a) ≠ none ↔
      (R.references f).left t ≠ none := by rw [hL]; cases (R.references f).left t <;> simp
  unfold localFault EpisodeLocal.Fault
  change _ ∨ _ ↔ _ ∨ _
  apply or_congr hU
  rw [hs]
  cases hsel : (R.references f).select (Q).B t with
  | none => simp
  | some m =>
    simp only [Option.map_some,Option.some.injEq,exists_eq_left',add_sub_add_right_eq_sub]
    apply or_congr
    · exact exists_congr fun j => source_fault_translate ((S).ordinary j) f a t _
    · exact and_congr hn (source_fault_translate (S).extra f a t _)

private theorem ordinary_fault_congr {f f' : ℤ → α} {t l b : ℤ}
    (hl : l ≤ t) (hb : t+P.lastOffset ≤ b) (h : AgreesOn f f' l b)
    (j : Fin (g+1)) {u : ℤ} (hu : 0 ≤ u) (hu' : u < (Q).B) :
    (((S).ordinary j).window f).Fault t u ↔ (((S).ordinary j).window f').Fault t u := by
  let R := (Q).ordinaryRole α
  let D := (Q).ordinary
  have hE := (Q).ordinaryExtent_le α
  change D.right R.extension ((Q).B-1 : ℤ)+((Q).ordinaryRule α).r+R.extension+(Q).mainSpan ≤ e at hE
  have hspan : 0 ≤ (Q).mainSpan := D.span_nonneg
  have hExt : 0 ≤ R.extension := by
    have := R.radius_nonneg
    unfold PeriodicRoleSizes.extension PeriodicRoleSizes.padding PeriodicRoleSizes.span
    positivity
  have hR := D.right_le_max R.extension hu'
  change _ ≤ D.right R.extension ((Q).B-1 : ℤ) at hR
  have hR₀ := D.right_ge_base R.extension hu
  have hR' := D.right_base_large
  have hL := D.left_nonneg hu
  have hL' := D.leftMax_nonneg
  have hd : 0 ≤ (D.spacing : ℤ) := by positivity
  have hG := P.gap_large
  have h₁ := P.roleCenter_ge (.ordinary j)
  have h₂ := P.roleCenter_le (.ordinary j)
  change (C).gap ≤ (C).ordinaryCenter j at h₁
  change (C).ordinaryCenter j ≤ (C).extraCenter g at h₂
  have hEN := (Q).extent_nonneg α
  have hGap : e ≤ (C).gap := by omega
  have hC := hGap.trans h₁
  have hr : (Q).mainSpan+((Q).ordinaryRule α).r ≤ e := by omega
  unfold lastOffset at hb
  apply source_fault_congr ((S).ordinary j) hspan _ _ h
  · change l ≤ t+(C).ordinaryCenter j+D.left u-(Q).mainSpan-((Q).ordinaryRule α).r
    omega
  · change t+(C).ordinaryCenter j+D.right R.extension u+max R.extension (Q).mainSpan+
      ((Q).ordinaryRule α).r ≤ b
    have hv := max_le (le_add_of_nonneg_right hspan) (le_add_of_nonneg_left hExt)
    omega

private theorem extra_fault_congr {f f' : ℤ → α} {t l b : ℤ}
    (hl : l ≤ t) (hb : t+P.lastOffset ≤ b) (h : AgreesOn f f' l b)
    {u : ℤ} (hu : 0 ≤ u) (hu' : u < (Q).B) :
    ((S).extra.window f).Fault t u ↔ ((S).extra.window f').Fault t u := by
  let R := (Q).extraRole α
  let D := (Q).extra α
  have hE := (Q).extraExtent_le α
  change D.right R.extension ((Q).B-1 : ℤ)+((Q).extraRule α).r+R.extension+D.spacing+
    ((Q).B-1 : ℤ)*(Q).rightSlope α+(Q).rightSpan α+(Q).mainSpan ≤ e at hE
  have hspan : 0 ≤ (Q).mainSpan := D.span_nonneg
  have hExt : 0 ≤ R.extension := by
    have := R.radius_nonneg
    unfold PeriodicRoleSizes.extension PeriodicRoleSizes.padding PeriodicRoleSizes.span
    positivity
  have hR := D.right_le_max R.extension hu'
  change _ ≤ D.right R.extension ((Q).B-1 : ℤ) at hR
  have hR₀ := D.right_ge_base R.extension hu
  have hR' := D.right_base_large
  have hL := D.left_nonneg hu
  have hL' := D.leftMax_nonneg
  have hd : 0 ≤ (D.spacing : ℤ) := by positivity
  have hZ : 0 ≤ ((Q).B-1 : ℤ)*(Q).rightSlope α := by
    have hB : (1 : ℤ) ≤ (Q).B := by exact_mod_cast (Q).B_pos
    exact mul_nonneg (by omega) P.referenceBands.slope_nonneg
  have hW := (Q).rightSpan_nonneg α
  have hG := P.gap_large
  have h₁ := P.roleCenter_ge .extra
  change (C).gap ≤ (C).extraCenter g at h₁
  have hEN := (Q).extent_nonneg α
  have hGap : e ≤ (C).gap := by omega
  have hC := hGap.trans h₁
  have hr : (Q).mainSpan+((Q).extraRule α).r ≤ e := by omega
  unfold lastOffset at hb
  apply source_fault_congr (S).extra hspan _ _ h
  · change l ≤ t+(C).extraCenter g+D.left u-(Q).mainSpan-((Q).extraRule α).r
    omega
  · change t+(C).extraCenter g+D.right R.extension u+max R.extension (Q).mainSpan+
      ((Q).extraRule α).r ≤ b
    have hv := max_le (le_add_of_nonneg_right hspan) (le_add_of_nonneg_left hExt)
    omega

theorem localFault_congr {f f' : ℤ → α} {t l b : ℤ}
    (hl : l ≤ t) (hb : t+P.lastOffset ≤ b) (h : AgreesOn f f' l b) :
    P.localFault f t ↔ P.localFault f' t := by
  let R := (S).references
  let X := (Q).extra α
  let Y := (Q).extraRole α
  let a := X.right Y.extension ((Q).B-1 : ℤ)
  have hG := P.gap_large
  have hE := (Q).extraExtent_le α
  have hleft := (Q).leftExtent_le α
  have h₀ := P.roleCenter_ge .extra
  have h₀' := P.roleCenter_le .left
  have hW := (Q).rightSpan_nonneg α
  have hw : 0 ≤ (Q).mainSpan := by unfold OuterScales.mainSpan; positivity
  have hd : 0 ≤ (X.spacing : ℤ) := by positivity
  have hM : 0 ≤ ((Q).B-1 : ℤ)*(Q).rightSlope α := by
    have hB : (1 : ℤ) ≤ (Q).B := by exact_mod_cast (Q).B_pos
    exact mul_nonneg (by omega) P.referenceBands.slope_nonneg
  have he : 0 ≤ Y.extension := by
    have := Y.radius_nonneg
    unfold PeriodicRoleSizes.extension PeriodicRoleSizes.padding PeriodicRoleSizes.span
    positivity
  have ha : 0 ≤ a := by
    have hB : (1 : ℤ) ≤ (Q).B := by exact_mod_cast (Q).B_pos
    have ht := X.right_ge_base Y.extension (u := ((Q).B-1 : ℤ)) (by omega)
    have hh := X.right_base_large
    have hL := X.leftMax_nonneg
    change 0 ≤ X.right Y.extension ((Q).B-1 : ℤ)
    omega
  have hPad : 0 ≤ (Q).leftRole.padding := by
    have := (Q).leftRole.radius_nonneg
    unfold PeriodicRoleSizes.padding
    positivity
  have hSpan : 0 ≤ (Q).leftRole.span := by unfold PeriodicRoleSizes.span; positivity
  change (C).gap ≤ (C).extraCenter g at h₀
  change (C).leftCenter ≤ (C).extraCenter g at h₀'
  have hGC : (C).leftCenter = (C).gap := rfl
  have hG' : 2*e < (C).leftCenter := hG
  have hGE : 2*e < (C).extraCenter g := hG.trans_le h₀
  have hEN := (Q).extent_nonneg α
  change a+((Q).extraRule α).r+Y.extension+X.spacing+
    ((Q).B-1 : ℤ)*(Q).rightSlope α+(Q).rightSpan α+(Q).mainSpan ≤ e at hE
  unfold lastOffset at hb
  have hL : (R.references f).left t = (R.references f').left t := by
    apply R.left_congr _ h
    change l ≤ t+(C).leftCenter-(Q).dA-((Q).leftRule α).r ∧
      t+(C).leftCenter+(Q).dA+((Q).leftRule α).r ≤ b
    unfold OuterScales.leftExtent at hleft
    omega
  have hR (v : ℤ) (hv : |v| ≤ (Q).rightSpan α) :
      (R.references f).right (Q).B (t+v) = (R.references f').right (Q).B (t+v) := by
    apply R.right_congr _ h
    have hTv := abs_le.mp hv
    change l ≤ t+v+((C).extraCenter g+a/2)-(X.spacing+a/2+((Q).B-1 : ℤ)*(Q).rightSlope α)-
      ((Q).extraRule α).r ∧
      t+v+((C).extraCenter g+a/2)+(X.spacing+a/2+((Q).B-1 : ℤ)*(Q).rightSlope α)+
        ((Q).extraRule α).r ≤ b
    omega
  have hR₀ : (R.references f).right (Q).B t = (R.references f').right (Q).B t :=
    by simpa using hR 0 (by simpa using hW)
  have hSelect : (R.references f).select (Q).B t = (R.references f').select (Q).B t := by
    unfold References.select
    rw [hL,hR₀]
  have hUnstable : (R.references f).Unstable (Q).B t ↔ (R.references f').Unstable (Q).B t := by
    apply EndSearch.unstable_congr hR₀
    intro v _ hv
    have h' := hR v hv
    change EndSearch.search _ _ _ _ (t+v+R.rightSource.center) =
      EndSearch.search _ _ _ _ (t+v+R.rightSource.center) at h'
    change EndSearch.search _ _ _ _ (t+R.rightSource.center+v) =
      EndSearch.search _ _ _ _ (t+R.rightSource.center+v)
    rw [add_right_comm t R.rightSource.center v]
    exact h'
  unfold localFault EpisodeLocal.Fault
  apply or_congr hUnstable
  rw [hSelect,hL]
  apply exists_congr
  intro m
  apply and_congr_right
  intro _
  have hB : (0 : ℤ) < (Q).B := by exact_mod_cast (Q).B_pos
  have hU := Int.emod_nonneg (m-t) hB.ne'
  have hU' := Int.emod_lt_of_pos (m-t) hB
  exact or_congr (exists_congr fun j => P.ordinary_fault_congr hl (by simpa only [lastOffset] using hb) h j hU hU')
    (and_congr_right fun _ => P.extra_fault_congr hl (by simpa only [lastOffset] using hb) h hU hU')

end PlacedOuter

end StarHeight.Params
