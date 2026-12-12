module

public import StarHeight.AdvancedHead
public import StarHeight.ParamsNormalize

@[expose] public section

namespace StarHeight.Params.Normalization

open EarlyPlan.Program
open scoped Classical

variable {α : Type*} {d : ℕ} (N : Normalization α d)

noncomputable def provisional (v : ShortStream α d) (s : ℤ) : ℤ :=
  ((N.phase v.template).adjustmentExists N.periodMod_pos N.endpointMod_pos v.template.period_pos
    (N.coprime v.template) N.lead (v.phase+s)).choose

theorem provisional_spec (v : ShortStream α d) (s : ℤ) :
    -N.lead-((N.periodMod*N.endpointMod).lcm v.template.period:ℕ) < N.provisional v s ∧
    N.provisional v s ≤ -N.lead ∧ ((N.periodMod*N.endpointMod:ℕ):ℤ) ∣ N.provisional v s ∧
    v.phase+s+N.provisional v s ≡ (N.phase v.template).choose (v.phase+s) [ZMOD (v.template.period:ℤ)] :=
  ((N.phase v.template).adjustmentExists N.periodMod_pos N.endpointMod_pos v.template.period_pos
    (N.coprime v.template) N.lead (v.phase+s)).choose_spec

theorem normalize_eq_provisional (v : ShortStream α d) (s : ℤ) :
    N.normalize v.val s = s+(if (N.phase v.template).isStandard (v.phase+s) then 0 else N.provisional v s) := by
  unfold normalize
  rw [dite_eq_left v.property]
  rfl


theorem normalize_eq_self_iff (v : ShortStream α d) (s : ℤ) :
    N.normalize v.val s = s ↔ (N.phase v.template).isStandard (v.phase+s) := by
  rw [N.normalize_eq_provisional v s]
  by_cases h : (N.phase v.template).isStandard (v.phase+s)
  · simp [h]
  · simp only [h,ite_false,iff_false]
    intro he
    have hp : N.provisional v s = 0 := by omega
    have hphase := (N.provisional_spec v s).2.2.2
    rw [hp,add_zero] at hphase
    exact h (Or.inr hphase)


theorem provisional_standard_dvd (v : ShortStream α d) (s : ℤ)
    (hAll : (N.phase v.template).all = false) (h : (N.phase v.template).isStandard (v.phase+s)) :
    ((N.periodMod*N.endpointMod).lcm v.template.period : ℕ) ∣ (N.provisional v s).natAbs := by
  have hp := N.provisional_spec v s
  apply Nat.lcm_dvd (Int.ofNat_dvd_left.mp hp.2.2.1)
  have hStd : v.phase+s ≡ (N.phase v.template).choose (v.phase+s) [ZMOD (v.template.period:ℤ)] := by
    simpa [StandardPhase.isStandard,hAll] using h
  have hh : v.phase+s ≡ v.phase+s+N.provisional v s [ZMOD (v.template.period:ℤ)] := hStd.trans hp.2.2.2.symm
  exact Int.ofNat_dvd_left.mp (by simpa using Int.modEq_iff_dvd.mp hh)

theorem phase_of_normalized (v : ShortStream α d) (s : ℤ) (hAll : (N.phase v.template).all = false) :
    v.phase+N.normalize v.val s ≡ (N.phase v.template).choose (v.phase+s) [ZMOD (v.template.period:ℤ)] := by
  rw [N.normalize_eq_provisional v s,←add_assoc]
  by_cases he : (N.phase v.template).isStandard (v.phase+s)
  · simp only [he,ite_true,add_zero]
    simpa [StandardPhase.isStandard,hAll] using he
  · simpa only [he,ite_false] using (N.provisional_spec v s).2.2.2


/-- The same provisional displacement is obtained after shifting both the
stream and its reference point. -/
theorem provisional_shift (v : ShortStream α d) (s a : ℤ) :
    N.provisional (v.shift a) (s-a) = N.provisional v s := by
  let c := v.template
  let P := N.phase c
  let phase := v.phase+s
  let phase' := (v.shift a).phase+(s-a)
  have hc : (v.shift a).template = c := v.template_shift a
  have hphase : phase' ≡ phase [ZMOD (c.period:ℤ)] := by
    have h := (v.phase_shift a).add_right (s-a)
    rw [show v.phase+a+(s-a)=v.phase+s by ring] at h
    exact h
  have hg : ((c.period.gcd N.endpointMod : ℕ):ℤ) ∣ (c.period:ℤ) := by exact_mod_cast Nat.gcd_dvd_left c.period N.endpointMod
  have hp := P.stable (hphase.of_dvd hg)
  have hCompat : ((c.period.gcd N.endpointMod : ℕ):ℤ) ∣ P.choose phase-phase :=
    Int.modEq_iff_dvd.mp (P.compatible phase).symm
  have hu := EpisodeEndpoint.normalize_phase N.periodMod_pos N.endpointMod_pos c.period_pos
    (N.coprime c) phase (P.choose phase) N.lead hCompat
  have hs := N.provisional_spec (v.shift a) (s-a)
  rw [hc] at hs
  change _ ∧ _ ∧ _ ∧ phase'+N.provisional (v.shift a) (s-a) ≡ P.choose phase' [ZMOD (c.period:ℤ)] at hs
  rw [hp] at hs
  exact hu.unique ⟨hs.1,hs.2.1,hs.2.2.1,
    (hphase.symm.add_right _).trans hs.2.2.2⟩ (N.provisional_spec v s)


/-- The canonical residue modulo the combined normalization period. -/
noncomputable def relativeResidue (n p : ℕ) (x : ℤ) : ℤ :=
  if h : ∃ z : ℤ, (0 ≤ z ∧ z < (n.lcm p : ℕ)) ∧ (n:ℤ) ∣ z ∧ z ≡ x [ZMOD (p:ℤ)] then h.choose else 0

theorem relativeResidue_eq (n p : ℕ) (x y : ℤ) (hn : 0 < n) (hp : 0 < p)
    (hd : (n:ℤ) ∣ y) (hm : y ≡ x [ZMOD (p:ℤ)]) : relativeResidue n p x = y % (n.lcm p : ℕ) := by
  let L := n.lcm p
  let z := y % (L:ℤ)
  have hL : (0:ℤ) < L := by exact_mod_cast Nat.lcm_pos hn hp
  have hz : 0 ≤ z ∧ z < L := ⟨Int.emod_nonneg _ hL.ne',Int.emod_lt_of_pos _ hL⟩
  have hn' : (n:ℤ) ∣ (L:ℤ) := by exact_mod_cast Nat.dvd_lcm_left n p
  have hp' : (p:ℤ) ∣ (L:ℤ) := by exact_mod_cast Nat.dvd_lcm_right n p
  have hmod := Int.mod_modEq y (L:ℤ)
  have hmd : (n:ℤ) ∣ z := Int.modEq_zero_iff_dvd.mp ((hmod.of_dvd hn').trans (Int.modEq_zero_iff_dvd.mpr hd))
  have he := (hmod.of_dvd hp').trans hm
  have hex : ∃ x' : ℤ, (0 ≤ x' ∧ x' < (n.lcm p : ℕ)) ∧ (n:ℤ) ∣ x' ∧ x' ≡ x [ZMOD (p:ℤ)] :=
    ⟨z,hz,hmd,he⟩
  obtain ⟨h0,h1,h2⟩ := hex.choose_spec
  unfold relativeResidue
  rw [dite_eq_left hex]
  exact AdvancedRow.residue_eq_of_crt rfl hn hp h0 hz
    ((Int.modEq_zero_iff_dvd.mpr h1).trans (Int.modEq_zero_iff_dvd.mpr hmd).symm) (h2.trans he.symm)

/-- Only the phase at the normalized base and the relative displacement
enter the residue carried by the wrap bit. -/
theorem provisional_relative (v : ShortStream α d) (s δ originPhase : ℤ)
    (he : originPhase ≡ (N.phase v.template).choose (v.phase+s) [ZMOD (v.template.period:ℤ)]) :
    relativeResidue (N.periodMod*N.endpointMod) v.template.period
      ((N.phase v.template).choose (originPhase+δ)-(N.phase v.template).choose originPhase-δ) =
      (N.provisional v (s+δ)-N.provisional v s) % (((N.periodMod*N.endpointMod).lcm v.template.period:ℕ):ℤ) := by
  let D := N.phase v.template
  let p := v.template.period
  let g := p.gcd N.endpointMod
  have hg : (g:ℤ) ∣ (p:ℤ) := by exact_mod_cast Nat.gcd_dvd_left p N.endpointMod
  have hclass : originPhase ≡ v.phase+s [ZMOD (g:ℤ)] := (he.of_dvd hg).trans (D.compatible (v.phase+s))
  have hS0 : D.choose originPhase = D.choose (v.phase+s) := D.stable hclass
  have hS1 : D.choose (originPhase+δ) = D.choose (v.phase+(s+δ)) := D.stable (by
    simpa only [add_assoc] using hclass.add_right δ)
  have hx := N.provisional_spec v s
  have hy := N.provisional_spec v (s+δ)
  apply relativeResidue_eq _ _ _ _ (Nat.mul_pos N.periodMod_pos N.endpointMod_pos) v.template.period_pos
    (dvd_sub hy.2.2.1 hx.2.2.1)
  rw [hS0,hS1]
  have hm := (hy.2.2.2.sub hx.2.2.2).sub_right δ
  convert hm using 1
  ring

end StarHeight.Params.Normalization
