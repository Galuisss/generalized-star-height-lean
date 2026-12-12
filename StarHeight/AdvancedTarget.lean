module

public import StarHeight.AdvancedCandidate
public import StarHeight.AdvancedNormalization

@[expose] public section

namespace StarHeight.EarlyPlan.Program

open OAI.GeneralizedStarHeight
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint EpisodeCompetition EarlyEnds
open scoped Classical

variable {α M W : Type*} [Monoid M] [Fintype M] [AddCommGroup W] {g K r d N : ℕ}

noncomputable def AdvancedHead.row {h r : ℕ} (M : AdvancedHead h r) (a : ℤ) : AdvancedRow r :=
  if hA : |a| ≤ h then M.rows (AdvancedHead.index h a hA) else ⟨false,false,false,false,false,false,false,false,fun _ _ => ⟨0,by positivity⟩⟩

@[simp] theorem AdvancedHead.row_inside {h r : ℕ} (M : AdvancedHead h r) (a : ℤ) (ha : |a| ≤ h) :
    M.row a = M.rows (AdvancedHead.index h a ha) := dite_eq_left ha

/-- All receiver quantities are supplied separately from the finite head message. -/
structure AdvancedReading (W : Type*) [AddCommGroup W] where
  scale : Scale
  span : ℤ
  normalizationBound : ℤ
  period : ℤ
  lead : ℤ
  lag : ℤ
  clock : ℤ →+ W
  bad : Set W
  disagreement : ℤ
  adjustment : ℤ
  residue : ℤ → ℤ

noncomputable def AdvancedReading.distance {W : Type*} [AddCommGroup W] (R : AdvancedReading W)
    {h r : ℕ} (M : AdvancedHead h r) (a : ℤ) : ℤ :=
  R.disagreement-a-(M.row a).normalizedDifference M.originStandard R.period R.lead (R.residue a)

noncomputable def AdvancedReading.vote {W : Type*} [AddCommGroup W] (R : AdvancedReading W)
    {h r : ℕ} (M : AdvancedHead h r) (a : ℤ) : Prop :=
  (M.row a).secondary R.scale R.span R.normalizationBound
    (R.clock (R.disagreement-a+R.adjustment-R.lag) ∈ R.bad) (R.distance M a)

noncomputable def AdvancedReading.middle {W : Type*} [AddCommGroup W] (R : AdvancedReading W)
    {h r : ℕ} (M : AdvancedHead h r) (a : ℤ) : Prop :=
  (M.row a).near = true ∧ (M.row a).pure = true ∧
    65*R.scale.restartLength ≤ 100*R.distance M a

/-- The first contest uses the head reference score for the slot's reference
kind, and the second uses the disagreement's reconstructed residue. -/
noncomputable def AdvancedHead.first {h : ℕ} {M₀ : Type*} [Fintype M₀] (M : AdvancedHead h r) (S : Scheme α M₀ g K r) : Contest :=
  S.C.scored S.move (fun a => (M.row a).headFault = true) (S.allowed false)
    (fun p a => if hp : p ∈ S.positions then
      let spec := (S.label p hp).2.2
      a+((M.row a).reference spec.1 spec.2.1).val
    else a)

noncomputable def AdvancedHead.second {h : ℕ} {M₀ : Type*} [Fintype M₀] (M : AdvancedHead h r) (R : AdvancedReading W)
    (S : Scheme α M₀ g K r) : Contest :=
  S.C.scored S.move (R.vote M) (S.allowed true)
    (fun _ a => a+M.disagreementResidue R.disagreement a)

/-- A relative pair which would survive the two competitions and finish. -/
def relativePotential (C₁ C₂ : Contest) (S : Finset ℤ) (middle : ℤ → Prop) (k t : ℤ) : Prop :=
  k ∈ S ∧ (FirstSurvives C₁ C₂ S k t ∨ SecondSurvives C₁ C₂ S k t) ∧ ¬middle t

noncomputable def relativeTarget (C₁ C₂ : Contest) (S : Finset ℤ) (middle : ℤ → Prop) : Option (ℤ×ℤ) :=
  if h : ∃ p : ℤ×ℤ, relativePotential C₁ C₂ S middle p.1 p.2 then some h.choose else none

noncomputable def AdvancedHead.target {h : ℕ} {M₀ : Type*} [Fintype M₀] (M : AdvancedHead h r) (R : AdvancedReading W)
    (S : Scheme α M₀ g K r) : Option (ℤ×ℤ) :=
  relativeTarget (M.first S) (M.second R S) S.positions (R.middle M)

variable (P : Program α W M g K r d N)

/-- The two relative contests have the physical votes and ranks on the
bounded displacements which enter a lookup. -/
structure RelativeChart (f : ℤ → α) (s : ℤ) (C₁ C₂ : Contest) (middle : ℤ → Prop) : Prop where
  first : ∀ t, |t-s| ≤ P.S.H → Compare (P.S.first P.A f) C₁ P.S.positions t (-s) P.S.H
  second : Compare (P.S.second P.A f) C₂ P.S.positions s (-s) P.S.H
  finish : ∀ k t, k-s ∈ P.S.positions → k-t ∈ P.S.positions → P.S.candidate P.A f t →
    (P.middle f t ↔ middle (t-s))

theorem RelativeChart.potential {f : ℤ → α} {s k t : ℤ} {C₁ C₂ : Contest} {middle : ℤ → Prop}
    (H : P.RelativeChart f s C₁ C₂ middle) (hs : ¬P.S.eligible P.A f s) (hc : P.S.contact P.A f s = none) :
    P.S.potential P.A f (P.middle f) s k t ↔ relativePotential C₁ C₂ P.S.positions middle (k-s) (t-s) := by
  constructor
  · intro hp
    obtain ⟨hk,ha,hm⟩ := hp
    have hT := P.S.accepts_offset P.A f ha
    have hfirst := H.first s (by simpa using P.S.nonneg)
    have hsec := H.second
    have hcommon := Compare.common (t := t) H.first P.S.nonneg hk
    refine ⟨hk,?_,mt (H.finish k t hk hT (P.S.no_contact_pair P.A f ha hk hs hc).selected.passes.eligible).mpr hm⟩
    rcases ha with ha|ha
    · exact .inl ⟨by simpa only [sub_eq_add_neg] using (hfirst.selected hk).mp ha.selected,
        by simpa only [sub_eq_add_neg] using (hsec.no_other hk).mp ha.no_other⟩
    · exact .inr ⟨by simpa only [sub_eq_add_neg] using (hsec.selected hk).mp ha.selected,
        by simpa only [sub_eq_add_neg] using (hfirst.no_other hk).mp ha.no_other,
        by simpa only [sub_eq_add_neg] using hcommon.mp ha.common_origin⟩
  · intro hp
    obtain ⟨hk,ha,hm⟩ := hp
    have hfirst := H.first s (by simpa using P.S.nonneg)
    have hsec := H.second
    have hcommon := Compare.common (t := t) H.first P.S.nonneg hk
    have hAcc : P.S.accepts P.A f k t := by
      rcases ha with ha|ha
      · exact .inl ⟨(hfirst.selected hk).mpr ha.selected,(hsec.no_other hk).mpr ha.no_other⟩
      · exact .inr ⟨(hsec.selected hk).mpr ha.selected,(hfirst.no_other hk).mpr ha.no_other,
          hcommon.mpr ha.common_origin⟩
    have hT := P.S.accepts_offset P.A f hAcc
    exact ⟨hk,hAcc,mt (H.finish k t hk hT (P.S.no_contact_pair P.A f hAcc hk hs hc).selected.passes.eligible).mp hm⟩

/-- If the origin has no contact, the reconstructed competition selects the
same pair, expressed as displacements from the origin. -/
theorem RelativeChart.target {f : ℤ → α} {s : ℤ} {C₁ C₂ : Contest} {middle : ℤ → Prop}
    (H : P.RelativeChart f s C₁ C₂ middle) (hs : ¬ P.S.eligible P.A f s)
    (hc : P.S.contact P.A f s = none) :
    relativeTarget C₁ C₂ P.S.positions middle =
      (P.S.target P.A f (P.middle f) s).map (fun pair => (pair.1-s,pair.2-s)) := by
  unfold relativeTarget
  split_ifs with ht
  · obtain h := ht.choose_spec
    let k := ht.choose.1+s
    let t := ht.choose.2+s
    have hf : P.S.potential P.A f (P.middle f) s k t := by
      apply (H.potential P hs hc).mpr
      simpa only [k,t,add_sub_cancel_right] using h
    rw [P.S.target_eq P.A f (P.middle f) hs hf]
    simp only [Option.map_some,k,t,add_sub_cancel_right,Prod.mk.eta]
  · unfold Scheme.target
    rw [hc]
    have hNone : ¬ ∃ p : ℤ×ℤ, P.S.potential P.A f (P.middle f) s p.1 p.2 := by
      rintro ⟨⟨k,t⟩,he⟩
      exact ht ⟨(k-s,t-s),(H.potential P hs hc).mp he⟩
    simp only [hNone,dite_false,Option.map_none]

end StarHeight.EarlyPlan.Program
