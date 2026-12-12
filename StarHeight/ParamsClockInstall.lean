module

public import StarHeight.ParamsPhaseInstall
public import StarHeight.ParamsOuterClock
public import StarHeight.ParamsOuterPeriodic

/-! The sparse clock, the three meshes, and the common integer lag. -/

@[expose] public section

open OAI.GeneralizedStarHeight
open StarHeight.EpisodeOuter
open scoped BigOperators Classical

namespace StarHeight.Params.EarlyScales

variable {E α M : Type*} [Fintype E] [Fintype α] [Monoid M] [Fintype M]
  {g K r k : ℕ} {C : EpisodeCompetition.Compact E K r} {j : E → Fin g}
  (S : EarlyScales C g (Fintype.card M) j)

noncomputable def compensationLimit : ℕ :=
  max S.periodFloor (2^r) ^ 2 * ((S.positions.card+2)*(128*EpisodeClock.netSize))+1

noncomputable def denominatorBound (α : Type*) [Fintype α] (P : Finset ℤ) (Q : OuterScales) : ℕ :=
  let R : PlacedOuter α g := PlacedOuter.create Q g 0 0 le_rfl le_rfl
  max (max Q.B Q.monoidCard.factorial)
    (max (R.terminalSizes (2^r) (by positivity)).spacing (1+∑ x ∈ P, x.natAbs))

set_option maxHeartbeats 2400000 in
structure ClockLayout (S : EarlyScales C g (Fintype.card M) j) (ε : Fin k → ℤ) where
  jitter : ℤ
  jitter_nonneg : 0 ≤ jitter
  jitter_bound : ∀ i, |ε i| ≤ jitter
  time : Fin k → ℤ
  time_form : ∃ G : ℤ, 2*(jitter+S.compensationLimit+S.margin) < G ∧ ∀ i, time i = G*3^i.val
  time_positive : ∀ i a, 0 < positionVariant time ε i a
  spec : EpisodeClock.Specification (Tag M g S.outerMod)
    (EpisodeClock.BatchIndex (↥(clockTranslations S.positions time ε S.compensationLimit S.margin)))
    (clockTranslations S.positions time ε S.compensationLimit S.margin)
    (clockAvoided S.positions time ε (S.rejectBound α) S.compensationLimit)
  final : OuterClock α (Tag M g S.outerMod) _ spec S.outerMod S.outerMod_pos S.margin
    S.margin_pos.le (S.periodFloor+S.rejectBound α) (Fintype.card M)
    (denominatorBound (r := r) (g := g) α
      ((clockTranslations S.positions time ε S.compensationLimit S.margin) ∪
        (clockAvoided S.positions time ε (S.rejectBound α) S.compensationLimit)))

set_option maxHeartbeats 2400000 in
theorem exists_clockLayout (ε : Fin k → ℤ) :
    Nonempty (ClockLayout (α := α) S ε) := by
  classical
  let J := ∑ i : Fin k, |ε i|
  have hJ : 0 ≤ J := Finset.sum_nonneg fun i _ => abs_nonneg (ε i)
  have hε (i : Fin k) : |ε i| ≤ J :=
    Finset.single_le_sum (fun i _ => abs_nonneg (ε i)) (Finset.mem_univ i)
  let G : ℤ := 100*(J+S.margin+S.rejectBound α+S.compensationLimit+1)
  have hM := S.margin_pos
  have hH : (0 : ℤ) ≤ S.rejectBound α := by positivity
  have hK : (0 : ℤ) ≤ S.compensationLimit := by positivity
  have hG : 2*(J+S.compensationLimit+S.margin) < G := by dsimp [G]; omega
  let t (i : Fin k) : ℤ := G*(3:ℤ)^i.val
  have ht (i : Fin k) (a : Bool) : 0 < positionVariant t ε i a := by
    have hg : 0 ≤ G := by omega
    have hh : G ≤ t i := le_mul_of_one_le_right hg (one_le_pow₀ (by decide))
    have h := abs_le.mp (hε i)
    cases a <;> unfold positionVariant <;> simp <;> omega
  let A := clockTranslations S.positions t ε S.compensationLimit S.margin
  let O := clockAvoided S.positions t ε (S.rejectBound α) S.compensationLimit
  have hO : ∀ x ∈ O, x ≠ 0 := fun x hx =>
    (clockAvoided_positive (fun p hp => (S.position_room hp).1) ht x hx).ne'
  obtain ⟨F⟩ := EpisodeClock.exists_sparse_clock (Tag M g S.outerMod) A O hO
  obtain ⟨R⟩ := exists_outerClock (α := α) F S.outerMod S.outerMod_pos S.margin
    S.margin_pos.le (S.periodFloor+S.rejectBound α) (Fintype.card M) (denominatorBound (r := r) (g := g) α (A∪O))
  exact ⟨⟨J,hJ,hε,t,⟨G,hG,fun _ => rfl⟩,ht,F,R⟩⟩

namespace ClockLayout

variable {S} {ε : Fin k → ℤ} (L : ClockLayout (α := α) S ε)

theorem time_separated {i j : Fin k} (h : i ≠ j) :
    2*(L.jitter+S.compensationLimit) < |L.time i-L.time j| := by
  obtain ⟨G,hG,hEq⟩ := L.time_form
  have hGp : 0 < G := by
    have := L.jitter_nonneg
    have := S.margin_pos
    have : (0 : ℤ) ≤ S.compensationLimit := by positivity
    omega
  have hne : (3 : ℤ)^i.val ≠ (3 : ℤ)^j.val := fun e => h (Fin.ext (powThree_strict.injective e))
  have hpos : 0 < |(3 : ℤ)^i.val-3^j.val| := abs_pos.mpr (sub_ne_zero.mpr hne)
  rw [hEq,hEq,←mul_sub,abs_mul,abs_of_pos hGp]
  have hn := S.margin_pos
  exact (show 2*(L.jitter+S.compensationLimit) < G by omega).trans_le
    (le_mul_of_one_le_right hGp.le (by omega))

noncomputable def preliminaryPlacement : PlacedOuter α g :=
  PlacedOuter.create L.final.scales g 0 0 le_rfl le_rfl

noncomputable def terminalSizes : TerminalSizes :=
  L.preliminaryPlacement.terminalSizes (2^r) (by positivity)

noncomputable def lag : ℤ :=
  (L.final.period : ℤ)*L.terminalSizes.spacing.factorial*
    (S.earlyEnd+10*S.margin+L.terminalSizes.adjustLength+2)

theorem lag_larger :
    S.earlyEnd+10*S.margin+L.terminalSizes.adjustLength+2 ≤ L.lag := by
  unfold lag
  apply le_mul_of_one_le_left
  · have := S.earlyEnd_nonneg
    have := S.margin_pos
    positivity
  · have hN := L.final.period_pos
    have hF := Nat.factorial_pos L.terminalSizes.spacing
    exact_mod_cast (Nat.mul_pos hN hF : 1 ≤ L.final.period*L.terminalSizes.spacing.factorial)

theorem early_le_lag : S.earlyEnd ≤ L.lag := by
  have := L.lag_larger
  have := S.margin_pos
  have h : (0 : ℤ) ≤ L.terminalSizes.adjustLength := by positivity
  omega

noncomputable def placement : PlacedOuter α g :=
  PlacedOuter.create L.final.scales g S.earlyEnd L.lag S.earlyEnd_nonneg L.early_le_lag

theorem terminalSizes_eq : L.placement.terminalSizes (2^r) (by positivity) = L.terminalSizes := rfl

theorem clock_lag : L.final.clock L.lag = 0 :=
  L.final.clock_of_dvd ((dvd_mul_right _ _).trans (dvd_mul_right _ _))

theorem lag_periods (q : ℕ) (hq : 0 < q) (hqd : q ≤ L.terminalSizes.spacing) : (q : ℤ) ∣ L.lag := by
  have hd : (q : ℤ) ∣ (L.terminalSizes.spacing.factorial : ℤ) := by exact_mod_cast Nat.dvd_factorial hq hqd
  exact (hd.trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)

theorem coprime_spacing : L.final.period.Coprime L.terminalSizes.spacing.factorial :=
  L.final.coprime_factorial ((le_max_left _ _).trans (le_max_right _ _))

theorem coprime_outerMod : L.final.period.Coprime S.outerMod :=
  L.final.coprime_of_le S.outerMod_pos ((le_max_left _ _).trans (le_max_left _ _))

theorem coprime_monoidFactorial : L.final.period.Coprime (Fintype.card M).factorial :=
  L.final.coprime_of_le (Nat.factorial_pos _) ((le_max_right _ _).trans (le_max_left _ _))

theorem coprime_template (c : Template α L.terminalSizes.spacing) :
    L.final.period.Coprime c.period :=
  L.coprime_spacing.of_dvd_right (Nat.dvd_factorial c.period_pos c.period_lt.le)

theorem exists_adjustments (F : TemplatePhases α L.terminalSizes.spacing S.periodFloor (2^r)) :
    ∃ δ : Template α L.terminalSizes.spacing → Template α L.terminalSizes.spacing → ℤ,
      (∀ c c', 0 ≤ δ c c' ∧ δ c c' ≤ S.compensationLimit) ∧
      ∀ c c' v, v ∈ F.disagreementLengths c c' →
        (∀ p ∈ S.positions, L.final.clock (v+(p+δ c c')) ∉ L.spec.W) ∧
        ∀ i, L.final.clock (v+(L.time i+δ c c')) ∉ L.spec.W ∧
          L.final.clock (v+(L.time i+ε i+δ c c')) ∉ L.spec.W := by
  have hsub := clockTranslations_early_deep S.positions L.time ε S.compensationLimit S.margin
  apply F.exists_adjustments S.positions _ L.final.clock L.spec.W L.time ε S.compensationLimit (128*EpisodeClock.netSize)
    L.jitter L.jitter_nonneg L.jitter_bound (fun _ _ => L.time_separated)
  · unfold compensationLimit
    omega
  · intro p hp b
    exact hsub (Finset.mem_union_left _ (early_mem_clockList hp (Nat.le_of_lt_succ b.isLt)))
  · intro i b
    have h₁ := hsub (Finset.mem_union_right _ (deep_mem_clockList L.time ε i false (Nat.le_of_lt_succ b.isLt)))
    have h₂ := hsub (Finset.mem_union_right _ (deep_mem_clockList L.time ε i true (Nat.le_of_lt_succ b.isLt)))
    simpa only [positionVariant,Bool.false_eq_true,ite_false,ite_true,add_zero] using And.intro h₁ h₂
  · exact L.final.translate_count

end ClockLayout

end StarHeight.Params.EarlyScales
