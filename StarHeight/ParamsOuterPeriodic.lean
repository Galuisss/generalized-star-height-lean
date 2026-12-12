module

public import StarHeight.ParamsOuterGeometry
public import StarHeight.EpisodeOuterAvailable

/-! Periodic cut progressions inside the seeds and the markerless runs. -/

@[expose] public section

open OAI.GeneralizedStarHeight LocalMarkers WordIntervals
open StarHeight.EpisodeOuter

namespace StarHeight.Params

namespace PeriodicRoleSizes

variable (R : PeriodicRoleSizes)

theorem padding_has_room {p : ℕ} (hp : p < R.periodLimit) :
    (R.monoidCard : ℤ)*p + R.periodLimit ≤ R.padding := by
  have hm : (R.monoidCard : ℤ)*p ≤ (R.monoidCard : ℤ)*R.periodLimit :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hp.le) (by positivity)
  have hr := R.radius_nonneg
  have hd : (0 : ℤ) ≤ R.periodLimit := by positivity
  have he := R.padding_ge
  have hmul : ((R.monoidCard : ℤ)+2)*R.periodLimit =
      R.monoidCard*R.periodLimit + 2*R.periodLimit := by ring
  rw [hmul] at he
  omega

theorem progression_last_le {p : ℕ} (hp : p < R.periodLimit) :
    (R.mesh*R.B*R.factorial*p : ℕ) ≤ R.periodLimit*R.factorial*R.mesh*R.B := by
  calc
    _ ≤ R.mesh*R.B*R.factorial*R.periodLimit := Nat.mul_le_mul_left _ hp.le
    _ = _ := by ring

theorem progression_span_le {p : ℕ} (hp : p < R.periodLimit) :
    ((R.mesh*R.B*R.factorial*p : ℕ) : ℤ) ≤ R.span := by
  have h := R.progression_last_le hp
  unfold span
  have hi : ((R.mesh*R.B*R.factorial*p : ℕ) : ℤ) ≤ ((R.periodLimit*R.factorial*R.mesh*R.B : ℕ) : ℤ) := by exact_mod_cast h
  convert hi using 1
  push_cast
  ring

end PeriodicRoleSizes

namespace PlacedOuter

variable {α M V D : Type*} [Fintype α] [Monoid M] [Fintype M] [AddCommGroup V] [MetricSpace V]
  [Fintype D] {g : ℕ} (P : PlacedOuter α g)

local notation "C" => P.placement
local notation "Q" => P.placement.scales
local notation "S" => P.sources

variable (T : FreeMonoid α →* M) (E : EpisodeTerminal.Parameters α V)
  (hCard : (Q).monoidCard = Fintype.card M)
  (speed : D → ℝ) (ρ : ℝ)

theorem mainNet (h : ClockNet speed (progressionOffsets 0 (Q).B (Q).meshMain) ρ)
    (j : Fin g) (u : Fin (Q).B) : ClockNet speed ((S).offsets (.main j) u) ρ :=
  h.progression_translate ((C).mainCenter j)

variable {speed ρ}

private theorem periodicFamily {f v : ℤ → α} {r : Role g} {u : Fin (Q).B} {z : ℤ}
    (R : PeriodicRoleSizes) (hm : R.monoidCard = Fintype.card M)
    (hf : R.factorial = (Fintype.card M).factorial)
    (hR : R.offsets z = (S).offsets r u)
    {p : ℕ} (hp : p < R.periodLimit) (hper : Function.Periodic v (p : ℤ))
    (hnet : ∀ w, ∃ a ∈ R.periodOffsets z p, dist (E.clock a) w < ρ)
    {s d : ℤ} (hEnd : s+(C).lag+P.lastOffset ≤ d)
    (hZero : 0 ≤ z)
    (hAg : AgreesOn f v (s+(C).lag+z+R.padding-R.monoidCard*p)
      (s+(C).lag+z+R.padding+((R.mesh*R.B*R.factorial*p : ℕ) : ℤ))) :
    Nonempty (((S).plan T E).PeriodicFamily T E.clock ρ f s d r u) := by
  let A := (S).plan T E
  let k := s+(C).lag+z+R.padding
  have hSubset : R.periodOffsets z p ⊆ (S).offsets r u := hR ▸ R.periodOffsets_subset z hp
  have hLag := P.lag_large
  have hRoom := R.padding_has_room hp
  have hstart : s+A.earlyEnd ≤ k-(Fintype.card M : ℤ)*p := by
    change s+(C).earlyEnd ≤ _
    dsimp [k]
    rw [←hm]
    have : (0 : ℤ) ≤ R.periodLimit := by positivity
    omega
  have hAg' : AgreesOn f v (k-Fintype.card M*p)
      (k+((R.mesh*R.B*(Fintype.card M).factorial*p : ℕ) : ℤ)) := by
    simpa only [k,hm,hf] using hAg
  refine ⟨⟨R.periodOffsets z p,hSubset,hnet,A.backward f s * product T f (s+A.earlyEnd) k,?_,?_⟩⟩
  · intro a ha
    obtain ⟨i,hi,he⟩ := progressionOffsets_mem.mp ha
    have he' : s+(C).lag+a = k+((i*p*(Fintype.card M).factorial*R.B : ℕ) : ℤ) := by
      rw [he]
      dsimp [k]
      rw [hf]
      ring
    change _ * product T f (s+A.earlyEnd) (s+(C).lag+a) = _
    rw [he',prefix_progression T hper hstart hAg' i hi.le]
  · intro a ha
    obtain ⟨hlo,hhi⟩ := P.offsets_range (hSubset ha)
    have hgap := (C).gap_pos
    change s+(C).earlyEnd ≤ s+(C).lag+a ∧ s+(C).lag+a ≤ d
    omega

theorem leftFamily {ρ : ℝ} {f : ℤ → α} {s d : ℤ}
    (hCard : (Q).monoidCard = Fintype.card M) (hEnd : s+(C).lag+P.lastOffset ≤ d)
    (hNet : ∀ p : ℕ, 0 < p → p < (Q).dA →
      ∀ w, ∃ a ∈ (Q).leftRole.periodOffsets (C).leftCenter p, dist (E.clock a) w < ρ)
    (hEmpty : ((S).references.references f).left (s+(C).lag) = none) (u : Fin (Q).B) :
    Nonempty (((S).plan T E).PeriodicFamily T E.clock ρ f s d .left u) := by
  let z := s+(C).lag+(C).leftCenter
  have hK : (Q).dA ≤ (Q).leftSeed := by
    have hd := (Q).ordinary.spacing_ge
    unfold OuterScales.leftSeed OuterScales.dA
    nlinarith [sq_nonneg ((Q).ordinary.spacing : ℤ)]
  obtain ⟨v,⟨p,hp,hpd,hper⟩,hAg⟩ := markerless_reference ((Q).leftRule α) hK
    (z := z) hEmpty
  apply P.periodicFamily T E (Q).leftRole hCard (congrArg Nat.factorial hCard) rfl
    hpd hper (hNet p hp hpd) hEnd
  · exact (C).gap_pos.le
  · have hPad := (Q).leftRole.padding_has_room hpd
    have hSpan := (Q).leftRole.progression_span_le hpd
    have hz : (0 : ℤ) ≤ (Q).dA := by positivity
    have hSeed : (Q).leftRole.padding+(Q).leftRole.span ≤ (Q).leftSeed := by
      unfold OuterScales.leftSeed
      omega
    intro i hi hi'
    exact hAg i (by dsimp [z] at *; omega) (by dsimp [z] at *; omega)

private theorem searchFamily {ρ : ℝ} {f : ℤ → α} {s d : ℤ} {r : Role g} {u : Fin (Q).B}
    (hEnd : s+(C).lag+P.lastOffset ≤ d)
    (X : SearchSource α) (R : PeriodicRoleSizes)
    (hd : 2 ≤ X.d) (hK : 3*X.d^2 < X.K)
    (hδ : R.periodLimit = X.d) (hExt : R.extension = X.extension)
    (hm : R.monoidCard = Fintype.card M) (hf : R.factorial = (Fintype.card M).factorial)
    (hPlace : R.offsets (X.center+X.right u.val) = (S).offsets r u)
    (hCenter : 0 ≤ X.center+X.right u.val)
    (hWidth : X.left u.val+2*X.d ≤ X.right u.val)
    (hNet : ∀ p : ℕ, 0 < p → p < X.d →
      ∀ w, ∃ a ∈ R.periodOffsets (X.center+X.right u.val) p, dist (E.clock a) w < ρ)
    (hFault : ¬ (X.window f).Fault (s+(C).lag) u.val)
    (hEmpty : outerSearch (X.window f) (s+(C).lag) u.val = none) :
    Nonempty (((S).plan T E).PeriodicFamily T E.clock ρ f s d r u) := by
  have hδ' : (R.periodLimit : ℤ) = X.d := by exact_mod_cast hδ
  have hExt' : 0 ≤ X.extension := by
    rw [←hExt]
    have := R.radius_nonneg
    unfold PeriodicRoleSizes.extension PeriodicRoleSizes.padding PeriodicRoleSizes.span
    positivity
  obtain ⟨v,⟨p,hp,hpd,hp'⟩,hAg⟩ := markerless_window X.rule hd hK
    (X.window f) rfl (by change 2*(X.d : ℤ) ≤ X.right u.val-X.left u.val+X.extension; omega) hFault hEmpty
  have hpR : p < R.periodLimit := by rwa [hδ]
  apply P.periodicFamily T E R hm hf hPlace hpR hp' (hNet p hp hpd) hEnd hCenter
  have hPad := R.padding_has_room hpR
  have hSpan := R.progression_span_le hpR
  have he : R.padding+R.span+X.d ≤ X.extension := by
    rw [←hExt]
    unfold PeriodicRoleSizes.extension
    omega
  change AgreesOn f v (s+(C).lag+X.center+X.left u.val+X.d)
    (s+(C).lag+X.center+X.right u.val+X.extension-X.d+X.K) at hAg
  intro i hi hi'
  exact hAg i (by omega) (by omega)

theorem ordinaryFamily {ρ : ℝ} {f : ℤ → α} {s d : ℤ}
    (hCard : (Q).monoidCard = Fintype.card M) (hEnd : s+(C).lag+P.lastOffset ≤ d)
    (j : Fin (g+1)) (u : Fin (Q).B)
    (hNet : ∀ p : ℕ, 0 < p → p < (Q).ordinary.spacing →
      ∀ w, ∃ a ∈ ((Q).ordinaryRole α).periodOffsets
        ((C).ordinaryCenter j+(Q).ordinary.right ((Q).ordinaryRole α).extension u.val) p,
        dist (E.clock a) w < ρ)
    (hFault : ¬ ((S).ordinary j |>.window f).Fault (s+(C).lag) u.val)
    (hEmpty : outerSearch ((S).ordinary j |>.window f) (s+(C).lag) u.val = none) :
    Nonempty (((S).plan T E).PeriodicFamily T E.clock ρ f s d (.ordinary j) u) := by
  have hR := (Q).ordinary.right_ge_base ((Q).ordinaryRole α).extension
    (show (0 : ℤ) ≤ u.val by positivity)
  have hB := (Q).ordinary.right_base_large
  have hL := (Q).ordinary.left_nonneg (show (0 : ℤ) ≤ u.val by positivity)
  have hL' := (Q).ordinary.left_le_max (show (u.val : ℤ) < (Q).ordinary.B by exact_mod_cast u.isLt)
  have hZ := P.roleCenter_ge (.ordinary j)
  have hd : (0 : ℤ) ≤ (Q).ordinary.spacing := by positivity
  have hGap := (C).gap_pos
  change (C).gap ≤ (C).ordinaryCenter j at hZ
  apply P.searchFamily T E hEnd ((S).ordinary j) ((Q).ordinaryRole α)
    (Q).ordinary.spacing_ge (Nat.lt_succ_self _) rfl rfl hCard (congrArg Nat.factorial hCard) rfl
  · change 0 ≤ (C).ordinaryCenter j+(Q).ordinary.right ((Q).ordinaryRole α).extension u.val
    omega
  · change _ ≤ (Q).ordinary.right ((Q).ordinaryRole α).extension u.val
    change (Q).ordinary.left u.val + 2*(Q).ordinary.spacing ≤ _
    omega
  · exact hNet
  · exact hFault
  · exact hEmpty

theorem extraFamily {ρ : ℝ} {f : ℤ → α} {s d : ℤ}
    (hCard : (Q).monoidCard = Fintype.card M) (hEnd : s+(C).lag+P.lastOffset ≤ d)
    (u : Fin (Q).B)
    (hNet : ∀ p : ℕ, 0 < p → p < ((Q).extra α).spacing →
      ∀ w, ∃ a ∈ ((Q).extraRole α).periodOffsets
        ((C).extraCenter g+((Q).extra α).right ((Q).extraRole α).extension u.val) p,
        dist (E.clock a) w < ρ)
    (hFault : ¬ ((S).extra.window f).Fault (s+(C).lag) u.val)
    (hEmpty : outerSearch ((S).extra.window f) (s+(C).lag) u.val = none) :
    Nonempty (((S).plan T E).PeriodicFamily T E.clock ρ f s d .extra u) := by
  have hR := ((Q).extra α).right_ge_base ((Q).extraRole α).extension
    (show (0 : ℤ) ≤ u.val by positivity)
  have hB := ((Q).extra α).right_base_large
  have hL := ((Q).extra α).left_nonneg (show (0 : ℤ) ≤ u.val by positivity)
  have hL' := ((Q).extra α).left_le_max (show (u.val : ℤ) < ((Q).extra α).B by exact_mod_cast u.isLt)
  have hZ := P.roleCenter_ge .extra
  have hd : (0 : ℤ) ≤ ((Q).extra α).spacing := by positivity
  have hGap := (C).gap_pos
  change (C).gap ≤ (C).extraCenter g at hZ
  apply P.searchFamily T E hEnd (S).extra ((Q).extraRole α)
    ((Q).extra α).spacing_ge (Nat.lt_succ_self _) rfl rfl hCard (congrArg Nat.factorial hCard) rfl
  · change 0 ≤ (C).extraCenter g+((Q).extra α).right ((Q).extraRole α).extension u.val
    omega
  · change ((Q).extra α).left u.val + 2*((Q).extra α).spacing ≤ ((Q).extra α).right ((Q).extraRole α).extension u.val
    omega
  · exact hNet
  · exact hFault
  · exact hEmpty

end PlacedOuter

end StarHeight.Params
