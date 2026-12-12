module

public import StarHeight.ParamsOuterGeometry

/-! The read windows on each side of the physical cut. -/

@[expose] public section

open OAI.GeneralizedStarHeight LocalMarkers
open StarHeight.EpisodeOuter

namespace StarHeight.Params.PlacedOuter

variable {α V : Type*} [Fintype α] [AddCommGroup V] {g : ℕ} (P : PlacedOuter α g)

local notation "C" => P.placement
local notation "Q" => P.placement.scales
local notation "e" => P.placement.scales.extent α
local notation "S" => P.sources

private theorem left_reads :
    (S).references.LeftVisible 0 ((C).leftCenter-e) ((C).leftCenter+e) := by
  have he := (Q).leftExtent_le α
  have hp : 0 ≤ (Q).leftRole.padding := by
    have := (Q).leftRole.radius_nonneg
    unfold PeriodicRoleSizes.padding
    positivity
  have hs : 0 ≤ (Q).leftRole.span := by unfold PeriodicRoleSizes.span; positivity
  change _ ≤ (0 : ℤ)+(C).leftCenter-(Q).dA-((Q).leftRule α).r ∧
    0+(C).leftCenter+(Q).dA+((Q).leftRule α).r ≤ _
  unfold OuterScales.leftExtent at he
  omega

private theorem ordinary_reads (j : Fin (g+1)) (u : Fin (Q).B) :
    ((S).ordinary j).Visible 0 u.val ((C).ordinaryCenter j-e) ((C).ordinaryCenter j+e) := by
  have hu : (0 : ℤ) ≤ u.val := by positivity
  have hu' : (u.val : ℤ) < (Q).B := by exact_mod_cast u.isLt
  let R := (Q).ordinaryRole α
  let Q₀ := (Q).ordinary
  have he := (Q).ordinaryExtent_le α
  have he' : 0 ≤ R.extension := by
    have := R.radius_nonneg
    unfold PeriodicRoleSizes.extension PeriodicRoleSizes.padding PeriodicRoleSizes.span
    positivity
  have hL := Q₀.left_nonneg hu
  have hspan : 0 ≤ (Q).mainSpan := by unfold OuterScales.mainSpan; positivity
  have hR := Q₀.right_le_max R.extension hu'
  have hR' : 0 ≤ Q₀.right R.extension ((Q).B-1 : ℤ) := by
    have hB : (1 : ℤ) ≤ (Q).B := by exact_mod_cast (Q).B_pos
    have hb := Q₀.right_ge_base R.extension (u := ((Q).B-1 : ℤ)) (by omega)
    have h := Q₀.right_base_large
    have hh := Q₀.leftMax_nonneg
    have hd : 0 ≤ (Q₀.spacing : ℤ) := by positivity
    omega
  change Q₀.right R.extension ((Q).B-1 : ℤ) + ((Q).ordinaryRule α).r + R.extension + (Q).mainSpan ≤ e at he
  change _ ≤ 0+(C).ordinaryCenter j+Q₀.left u.val-((Q).ordinaryRule α).r ∧
    0+(C).ordinaryCenter j+Q₀.right R.extension u.val+((Q).ordinaryRule α).r ≤ _
  change _ ≤ Q₀.right R.extension ((Q).B-1 : ℤ) at hR
  omega

private theorem extra_reads (u : Fin (Q).B) :
    (S).extra.Visible 0 u.val ((C).extraCenter g-e) ((C).extraCenter g+e) := by
  have hu : (0 : ℤ) ≤ u.val := by positivity
  have hu' : (u.val : ℤ) < (Q).B := by exact_mod_cast u.isLt
  let R := (Q).extraRole α
  let Q₀ := (Q).extra α
  have he := (Q).extraExtent_le α
  have he' : 0 ≤ R.extension := by
    have := R.radius_nonneg
    unfold PeriodicRoleSizes.extension PeriodicRoleSizes.padding PeriodicRoleSizes.span
    positivity
  have hL := Q₀.left_nonneg hu
  have hR := Q₀.right_le_max R.extension hu'
  change _ ≤ Q₀.right R.extension ((Q).B-1 : ℤ) at hR
  have hB : (1 : ℤ) ≤ (Q).B := by exact_mod_cast (Q).B_pos
  have hR' : 0 ≤ Q₀.right R.extension ((Q).B-1 : ℤ) := by
    have hb := Q₀.right_ge_base R.extension (u := ((Q).B-1 : ℤ)) (by omega)
    have h := Q₀.right_base_large
    have hh := Q₀.leftMax_nonneg
    have hd : 0 ≤ (Q₀.spacing : ℤ) := by positivity
    omega
  have hspan := (Q).rightSpan_nonneg α
  have hmain : 0 ≤ (Q).mainSpan := by unfold OuterScales.mainSpan; positivity
  have hSp : 0 ≤ (Q₀.spacing : ℤ) := by positivity
  have hS : 0 ≤ (Q).rightSlope α := by unfold OuterScales.rightSlope; linarith [(Q).H_nonneg]
  have hbs : 0 ≤ ((Q).B-1 : ℤ) * (Q).rightSlope α := mul_nonneg (by omega) hS
  change Q₀.right R.extension ((Q).B-1 : ℤ) + ((Q).extraRule α).r + R.extension +
    Q₀.spacing + ((Q).B-1 : ℤ) * (Q).rightSlope α + (Q).rightSpan α + (Q).mainSpan ≤ e at he
  change _ ≤ 0+(C).extraCenter g+Q₀.left u.val-((Q).extraRule α).r ∧
    0+(C).extraCenter g+Q₀.right R.extension u.val+((Q).extraRule α).r ≤ _
  omega

private theorem right_reads :
    (S).references.RightVisible (Q).B 0 ((C).extraCenter g-e) ((C).extraCenter g+e) := by
  let R := (Q).extraRole α
  let Q₀ := (Q).extra α
  let h := Q₀.right R.extension ((Q).B-1 : ℤ)
  have he := (Q).extraExtent_le α
  have he' : 0 ≤ R.extension := by
    have := R.radius_nonneg
    unfold PeriodicRoleSizes.extension PeriodicRoleSizes.padding PeriodicRoleSizes.span
    positivity
  have hB : (1 : ℤ) ≤ (Q).B := by exact_mod_cast (Q).B_pos
  have hR' : 0 ≤ h := by
    have hb := Q₀.right_ge_base R.extension (u := ((Q).B-1 : ℤ)) (by omega)
    have hbase := Q₀.right_base_large
    have hh := Q₀.leftMax_nonneg
    have hd : 0 ≤ (Q₀.spacing : ℤ) := by positivity
    change 0 ≤ Q₀.right R.extension ((Q).B-1 : ℤ)
    omega
  have hspan := (Q).rightSpan_nonneg α
  have hmain : 0 ≤ (Q).mainSpan := by unfold OuterScales.mainSpan; positivity
  have hrad : 0 ≤ ((Q).extraRule α).r := (Int.natCast_nonneg _).trans ((Q).extraRule α).radius_ge
  change h + ((Q).extraRule α).r + R.extension + Q₀.spacing +
    ((Q).B-1 : ℤ) * (Q).rightSlope α + (Q).rightSpan α + (Q).mainSpan ≤ e at he
  change _ ≤ 0+((C).extraCenter g+h/2)-(Q₀.spacing+h/2+((Q).B-1 : ℤ)*(Q).rightSlope α)-
    ((Q).extraRule α).r ∧
    0+((C).extraCenter g+h/2)+(Q₀.spacing+h/2+((Q).B-1 : ℤ)*(Q).rightSlope α)+
      ((Q).extraRule α).r ≤ _
  omega

private theorem separated_centers {i j : ℤ} (hij : i < j) :
    i*(C).gap+e < j*(C).gap-e := by
  have hG := P.gap_large
  have h := mul_le_mul_of_nonneg_right (show i+1 ≤ j by omega) (C).gap_pos.le
  rw [add_mul,one_mul] at h
  omega

theorem suffixWindows (A : EpisodeTerminal.Parameters α V) {s l b : ℤ}
    (hlo : l ≤ s+(C).earlyEnd) (hI : (C).earlyEnd+A.adjustLength ≤ (C).lag)
    (hb : s+(C).lag+P.lastOffset ≤ b) :
    (S).SuffixWindows A s l b := by
  have hnon := P.early_nonneg
  have hLast := P.lastOffset_nonneg
  have hGap := P.gap_large
  have he := (Q).extent_nonneg α
  have hLag := P.lag_large
  have hLagEq : (S).lag = (C).lag := rfl
  refine ⟨⟨hlo,by change s+(C).earlyEnd+A.adjustLength ≤ b; omega⟩,?_ ,?_ ,?_ ,?_⟩
  · have h := P.left_reads
    have hh := P.roleCenter_le .left
    change (C).leftCenter ≤ (C).extraCenter g at hh
    obtain ⟨h₁,h₂⟩ := h
    unfold OuterPlacement.leftCenter at h₁ h₂ hh
    unfold lastOffset at hb
    change l ≤ _ ∧ _ ≤ b
    exact ⟨by omega,by omega⟩
  · have h := P.right_reads
    have hh := P.roleCenter_ge .extra
    change (C).gap ≤ (C).extraCenter g at hh
    obtain ⟨h₁,h₂⟩ := h
    unfold lastOffset at hb
    change l ≤ _ ∧ _ ≤ b
    exact ⟨by omega,by omega⟩
  · intro j u
    obtain ⟨h₁,h₂⟩ := P.ordinary_reads j u
    have hh := P.roleCenter_ge (.ordinary j)
    have hh' := P.roleCenter_le (.ordinary j)
    change (C).gap ≤ (C).ordinaryCenter j at hh
    change (C).ordinaryCenter j ≤ (C).extraCenter g at hh'
    unfold lastOffset at hb
    change l ≤ _ ∧ _ ≤ b
    exact ⟨by omega,by omega⟩
  · intro u
    obtain ⟨h₁,h₂⟩ := P.extra_reads u
    have hh := P.roleCenter_ge .extra
    change (C).gap ≤ (C).extraCenter g at hh
    unfold lastOffset at hb
    change l ≤ _ ∧ _ ≤ b
    exact ⟨by omega,by omega⟩


theorem fullWindows (A : EpisodeTerminal.Parameters α V) {s b : ℤ}
    (hI : (C).earlyEnd+A.adjustLength ≤ (C).lag)
    (hb : s+(C).lag+P.lastOffset ≤ b) :
    (S).FullWindows A s b := by
  have h := P.suffixWindows A (l := s) (by have := P.early_nonneg; omega) hI hb
  exact ⟨h.early,h.left,h.right,h.ordinary,h.extra⟩

theorem sendWindows (A : EpisodeTerminal.Parameters α V) {s : ℤ}
    (hI : (C).earlyEnd+A.adjustLength ≤ (C).lag) {r : Role g} {u : Fin (Q).B} {a : ℤ}
    (ha : a ∈ (S).offsets r u) : (S).SendWindows A s (s+(C).lag+a) r u := by
  have ha' := P.offset_bounds ha
  have hGap := (C).gap_pos
  have hExt := P.gap_large
  have hLag := P.lag_large
  have hLagEq : (S).lag = (C).lag := rfl
  have hEarly := P.early_nonneg
  have hE := (Q).extent_nonneg α
  have ha₀ := (P.offsets_range ha).1
  have hL := P.left_reads
  refine ⟨⟨by change s ≤ s+(C).earlyEnd; omega,by change s+(C).earlyEnd+A.adjustLength ≤ _; omega⟩,?_ ,?_ ,?_ ,?_⟩
  · intro hne
    have hFar : (C).leftCenter + e ≤ a := by
      have h := P.separated_centers (i := 1) (j := 2) (by norm_num)
      rw [one_mul] at h
      change (C).gap+e < _ at h
      have hC : 2*(C).gap ≤ P.roleCenter r := by
        cases r with
        | left => exact (hne rfl).elim
        | ordinary j => exact mul_le_mul_of_nonneg_right (by omega) hGap.le
        | main j => exact mul_le_mul_of_nonneg_right (by omega) hGap.le
        | extra => exact mul_le_mul_of_nonneg_right (by omega) hGap.le
      unfold OuterPlacement.leftCenter
      omega
    obtain ⟨h₁,h₂⟩ := hL
    have hl : (C).leftCenter=(C).gap := rfl
    change s ≤ _ ∧ _ ≤ _
    exact ⟨by omega,by omega⟩
  · intro j hr
    subst r
    obtain ⟨h₁,h₂⟩ := P.ordinary_reads j u
    have hl := P.roleCenter_ge (.ordinary j)
    change (C).gap ≤ (C).ordinaryCenter j at hl
    have hrad : 0 ≤ ((Q).ordinaryRule α).r :=
      (Int.natCast_nonneg _).trans ((Q).ordinaryRule α).radius_ge
    have hp := ((Q).ordinaryRole α).padding_ge
    have he : ((Q).ordinaryRole α).radius = ((Q).ordinaryRule α).r := rfl
    rw [he] at hp
    have hd : (0 : ℤ) ≤ ((Q).ordinaryRole α).periodLimit := by positivity
    have hm : 0 ≤ (((Q).ordinaryRole α).monoidCard+2 : ℤ)*((Q).ordinaryRole α).periodLimit :=
      mul_nonneg (by positivity) hd
    have h₃ := (((Q).ordinaryRole α).offsets_bounds ha).1
    change s ≤ _ ∧ _ ≤ _
    constructor
    · omega
    · change s+(C).lag+(C).ordinaryCenter j+(Q).ordinary.right ((Q).ordinaryRole α).extension u.val+
        ((Q).ordinaryRule α).r ≤ _
      omega
  · intro hr
    subst r
    obtain ⟨h₁,h₂⟩ := P.extra_reads u
    have hl := P.roleCenter_ge .extra
    change (C).gap ≤ (C).extraCenter g at hl
    have hp := ((Q).extraRole α).padding_ge
    have he : ((Q).extraRole α).radius = ((Q).extraRule α).r := rfl
    rw [he] at hp
    have hm : 0 ≤ (((Q).extraRole α).monoidCard+2 : ℤ)*((Q).extraRole α).periodLimit := by positivity
    have h₃ := (((Q).extraRole α).offsets_bounds ha).1
    change s ≤ _ ∧ _ ≤ _
    constructor
    · omega
    · change s+(C).lag+(C).extraCenter g+((Q).extra α).right ((Q).extraRole α).extension u.val+
        ((Q).extraRule α).r ≤ _
      omega
  · intro j hr i hi
    subst r
    have hsep := P.separated_centers (i := 2*(i.val:ℤ)+2) (j := 2*(j.val:ℤ)+3) (by omega)
    change (C).ordinaryCenter i+e < (C).mainCenter j-e at hsep
    change (C).mainCenter j ≤ a ∧ _ at ha'
    obtain ⟨h₁,h₂⟩ := P.ordinary_reads i u
    have hl := P.roleCenter_ge (.ordinary i)
    change (C).gap ≤ (C).ordinaryCenter i at hl
    change s ≤ _ ∧ _ ≤ _
    exact ⟨by omega,by omega⟩

theorem ordinary_receiver {j : Fin g} {i : Fin (g+1)} (hi : j.val < i.val)
    {u : Fin (Q).B} {a k b : ℤ} (ha : a ∈ (S).offsets (.main j) u) (hb : k+P.lastOffset ≤ b) :
    ((S).ordinary i).Visible (k-a) u.val k b := by
  obtain ⟨h₁,h₂⟩ := P.ordinary_reads i u
  have ha' := (P.offset_bounds ha).2
  change a ≤ (C).mainCenter j+e at ha'
  have hsep := P.separated_centers (i := 2*(j.val:ℤ)+3) (j := 2*(i.val:ℤ)+2) (by omega)
  change (C).mainCenter j+e < (C).ordinaryCenter i-e at hsep
  have hh := P.roleCenter_le (.ordinary i)
  change (C).ordinaryCenter i ≤ (C).extraCenter g at hh
  have hLo := (P.offsets_range ha).1
  have hG := (C).gap_pos
  unfold lastOffset at hb
  change k ≤ _ ∧ _ ≤ b
  exact ⟨by omega, by omega⟩

theorem extra_receiver {j : Fin g} {u : Fin (Q).B} {a k b : ℤ}
    (ha : a ∈ (S).offsets (.main j) u) (hb : k+P.lastOffset ≤ b) :
    (S).extra.Visible (k-a) u.val k b := by
  obtain ⟨h₁,h₂⟩ := P.extra_reads u
  have ha' := (P.offset_bounds ha).2
  change a ≤ (C).mainCenter j+e at ha'
  have hsep := P.separated_centers (i := 2*(j.val:ℤ)+3) (j := 2*(g:ℤ)+4) (by have := j.isLt; omega)
  change (C).mainCenter j+e < (C).extraCenter g-e at hsep
  have hLo := (P.offsets_range ha).1
  have hG := (C).gap_pos
  unfold lastOffset at hb
  change k ≤ _ ∧ _ ≤ b
  exact ⟨by omega,by omega⟩

theorem right_receiver {r : Role g} (hr : r ≠ .extra) {u : Fin (Q).B} {a k b : ℤ}
    (ha : a ∈ (S).offsets r u) (hb : k+P.lastOffset ≤ b) :
    (S).references.RightVisible (Q).B (k-a) k b := by
  obtain ⟨h₁,h₂⟩ := P.right_reads
  have ha' := (P.offset_bounds ha).2
  have hsep : P.roleCenter r + e < (C).extraCenter g-e := by
    cases r with
    | left =>
      simpa only [roleCenter,OuterPlacement.leftCenter,OuterPlacement.extraCenter,one_mul] using
        (P.separated_centers (i := 1) (j := 2*(g:ℤ)+4) (by omega))
    | ordinary j =>
      exact P.separated_centers (i := 2*(j.val:ℤ)+2) (j := 2*(g:ℤ)+4) (by have := j.isLt; omega)
    | main j =>
      exact P.separated_centers (i := 2*(j.val:ℤ)+3) (j := 2*(g:ℤ)+4) (by have := j.isLt; omega)
    | extra => exact (hr rfl).elim
  have hLo := (P.offsets_range ha).1
  have hG := (C).gap_pos
  unfold lastOffset at hb
  change k ≤ _ ∧ _ ≤ b
  exact ⟨by omega,by omega⟩

theorem anchorOrder {s d : ℤ} (hEnd : s+(C).lag+P.lastOffset ≤ d) :
    (S).AnchorOrder s d := by
  have hLag := P.lag_large
  have hGap := (C).gap_pos
  have he := (Q).extent_nonneg α
  have hG := P.gap_large
  unfold lastOffset at hEnd
  refine ⟨?_ ,?_ ,?_⟩
  · intro u
    have hL := (Q).ordinary.left_nonneg (show (0 : ℤ) ≤ u.val by positivity)
    have hZ := P.roleCenter_ge (.ordinary 0)
    change (C).gap ≤ (C).ordinaryCenter (0 : Fin (g+1)) at hZ
    change (C).earlyEnd ≤ (C).lag+(C).ordinaryCenter (0 : Fin (g+1))+(Q).ordinary.left u.val
    omega
  · intro u
    have h := (P.ordinary_reads (Fin.last g) u).2
    have hr := (Int.natCast_nonneg _).trans ((Q).ordinaryRule α).radius_ge
    have hC := P.roleCenter_le (.ordinary (Fin.last g))
    change (C).ordinaryCenter (Fin.last g) ≤ (C).extraCenter g at hC
    change s+(C).lag+(C).ordinaryCenter (Fin.last g)+
      (Q).ordinary.right ((Q).ordinaryRole α).extension u.val ≤ d
    change 0+(C).ordinaryCenter (Fin.last g)+(Q).ordinary.right ((Q).ordinaryRole α).extension u.val+
      ((Q).ordinaryRule α).r ≤ _ at h
    omega
  · intro u i j hij
    have hi := (P.ordinary_reads i u).2
    have hj := (P.ordinary_reads j u).1
    have hsep := P.separated_centers (i := 2*(i.val:ℤ)+2) (j := 2*(j.val:ℤ)+2) (by have h : i.val < j.val := hij; omega)
    change (C).ordinaryCenter i+e < (C).ordinaryCenter j-e at hsep
    have hr := (Int.natCast_nonneg _).trans ((Q).ordinaryRule α).radius_ge
    change (C).ordinaryCenter i+(Q).ordinary.right ((Q).ordinaryRole α).extension u.val ≤
      (C).ordinaryCenter j+(Q).ordinary.left u.val
    change 0+(C).ordinaryCenter i+(Q).ordinary.right ((Q).ordinaryRole α).extension u.val+
      ((Q).ordinaryRule α).r ≤ _ at hi
    change _ ≤ 0+(C).ordinaryCenter j+(Q).ordinary.left u.val-((Q).ordinaryRule α).r at hj
    omega

end StarHeight.Params.PlacedOuter
