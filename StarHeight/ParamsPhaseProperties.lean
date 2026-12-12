module

public import StarHeight.ParamsPhaseInstall

/-! The chosen phases as predicates on periodic streams and physical origins. -/

@[expose] public section

open OAI.GeneralizedStarHeight
open scoped Classical

namespace StarHeight.Params

variable {α : Type*} {d d₀ Be : ℕ}

namespace ShortStream

theorem shift_eq_of_phase_modEq (w : ShortStream α d) {x y : ℤ}
    (he : w.phase+x ≡ y [ZMOD (w.template.period : ℤ)]) :
    shiftStream w.val x = shiftStream w.template.representative.val y := by
  rw [←w.phase_spec,shiftStream_shift]
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp he
  have hper := w.template.representative.periodic.zsmul k
  change Function.Periodic _ (k • (w.template.period : ℤ)) at hper
  have hmul : k • (w.template.period : ℤ) = (w.template.period : ℤ)*k := by simp [mul_comm]
  change y-(w.phase+x)=(w.template.period : ℤ)*k at hk
  funext i
  change w.template.representative.val (i+(w.phase+x)) = w.template.representative.val (i+y)
  rw [show i+y = (i+(w.phase+x)) + k • (w.template.period : ℤ) by rw [hmul]; omega]
  exact (hper _).symm

end ShortStream

namespace TemplatePhases

variable (F : TemplatePhases α d d₀ Be)

def Legal (v : ℤ → α) (k : ℤ) : Prop :=
  ∃ h : DeepCross.ShortPeriod d v, let w : ShortStream α d := ⟨v,h⟩
    ∃ θ ∈ F.legal w.template, w.phase+k ≡ θ [ZMOD (w.template.period : ℤ)]

def Standard (v : ℤ → α) (k : ℤ) : Prop :=
  ∃ h : DeepCross.ShortPeriod d v, let w : ShortStream α d := ⟨v,h⟩
    (F.standard w.template).isStandard (w.phase+k)

noncomputable def phaseDelay (v : ℤ → α) : ℤ :=
  if h : DeepCross.ShortPeriod d v then F.trial (ShortStream.template ⟨v,h⟩) else 0

theorem legal_iff (w : ShortStream α d) (k : ℤ) :
    F.Legal w.val k ↔ ∃ θ ∈ F.legal w.template, w.phase+k ≡ θ [ZMOD (w.template.period : ℤ)] := by
  constructor
  · rintro ⟨h,hk⟩
    exact hk
  · exact fun h => ⟨w.property,h⟩

theorem standard_iff_stream (w : ShortStream α d) (k : ℤ) :
    F.Standard w.val k ↔ (F.standard w.template).isStandard (w.phase+k) := by
  constructor
  · rintro ⟨h,hk⟩
    exact hk
  · exact fun h => ⟨w.property,h⟩

theorem standard_iff_legal (w : ShortStream α d) (s : ℤ) :
    F.Standard w.val s ↔ F.Legal w.val (s+F.trial w.template) := by
  rw [F.standard_iff_stream,F.legal_iff,F.standard_iff]
  simp only [add_assoc]

theorem legal_shift (v : ℤ → α) (k a : ℤ) :
    F.Legal (shiftStream v a) (k-a) ↔ F.Legal v k := by
  by_cases hv : DeepCross.ShortPeriod d v
  · let w : ShortStream α d := ⟨v,hv⟩
    change F.Legal (w.shift a).val (k-a) ↔ F.Legal w.val k
    rw [F.legal_iff,F.legal_iff,ShortStream.template_shift]
    have h := (w.phase_shift a).add_right (k-a)
    rw [show w.phase+a+(k-a)=w.phase+k by ring] at h
    exact exists_congr fun θ => and_congr_right fun _ =>
      ⟨fun hθ => h.symm.trans hθ, fun hθ => h.trans hθ⟩
  · have h' : ¬ DeepCross.ShortPeriod d (shiftStream v a) :=
      fun h => hv ((shortPeriod_shiftStream v a).mp h)
    exact ⟨fun h => (h' h.choose).elim,fun h => (hv h.choose).elim⟩

theorem phaseDelay_shift (v : ℤ → α) (a : ℤ) :
    F.phaseDelay (shiftStream v a) = F.phaseDelay v := by
  by_cases h : DeepCross.ShortPeriod d v
  · let w : ShortStream α d := ⟨v,h⟩
    unfold phaseDelay
    rw [dite_eq_left ((shortPeriod_shiftStream v a).mpr h),dite_eq_left h]
    exact congrArg F.trial (w.template_shift a)
  · unfold phaseDelay
    rw [dite_eq_right (fun h' => h ((shortPeriod_shiftStream v a).mp h')),dite_eq_right h]

theorem standard_shift (v : ℤ → α) (s a : ℤ) :
    F.Standard (shiftStream v a) (s-a) ↔ F.Standard v s := by
  by_cases hv : DeepCross.ShortPeriod d v
  · let w : ShortStream α d := ⟨v,hv⟩
    change F.Standard (w.shift a).val (s-a) ↔ F.Standard w.val s
    rw [F.standard_iff_legal,F.standard_iff_legal,ShortStream.template_shift,
      show s-a+F.trial w.template=s+F.trial w.template-a by ring]
    exact F.legal_shift v _ a
  · have h' : ¬ DeepCross.ShortPeriod d (shiftStream v a) :=
      fun h => hv ((shortPeriod_shiftStream v a).mp h)
    exact ⟨fun h => (h' h.choose).elim,fun h => (hv h.choose).elim⟩

theorem standard_modEq (w : ShortStream α d) {s t : ℤ}
    (he : s ≡ t [ZMOD (w.template.period : ℤ)]) :
    F.Standard w.val s ↔ F.Standard w.val t := by
  rw [F.standard_iff_legal,F.standard_iff_legal,F.legal_iff,F.legal_iff]
  have h := (he.add_right (F.trial w.template)).add_left w.phase
  exact exists_congr fun θ => and_congr_right fun _ =>
    ⟨fun hx => h.symm.trans hx,fun hx => h.trans hx⟩

theorem standard_add_period (w : ShortStream α d) (s N : ℤ)
    (hN : (w.template.period : ℤ) ∣ N) :
    F.Standard w.val (s+N) ↔ F.Standard w.val s := by
  apply F.standard_modEq w
  apply Int.modEq_iff_dvd.mpr
  simpa only [sub_add_cancel_left] using dvd_neg.mpr hN

theorem legal_add_period (w : ShortStream α d) (k N : ℤ)
    (hN : (w.template.period : ℤ) ∣ N) :
    F.Legal w.val (k+N) ↔ F.Legal w.val k := by
  rw [F.legal_iff,F.legal_iff]
  have he : w.phase+(k+N) ≡ w.phase+k [ZMOD (w.template.period : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show w.phase+k-(w.phase+(k+N)) = -N by ring]
    exact dvd_neg.mpr hN
  exact exists_congr fun θ => and_congr_right fun _ =>
    ⟨fun h => he.symm.trans h,fun h => he.trans h⟩

theorem standard_normalize (A : Normalization α d) (hBe : A.endpointMod = Be)
    (hPhase : ∀ c, HEq (A.phase c) (F.standard c))
    (w : ShortStream α d) (s : ℤ) : F.Standard w.val (A.normalize w.val s) := by
  rw [F.standard_iff_stream]
  unfold Normalization.normalize
  rw [dite_eq_left w.property]
  have h : (A.phase w.template).isStandard
      (w.phase+s+A.offset w.template (w.phase+s)) := by
    unfold Normalization.offset StandardPhase.displacement
    split_ifs with h
    · simpa only [add_zero] using h
    · let D := A.phase w.template
      let q := w.phase+s
      let a := Classical.choose (StandardPhase.adjustmentExists D A.periodMod_pos A.endpointMod_pos
        w.template.period_pos (A.coprime _) A.lead q)
      have hA := Classical.choose_spec (StandardPhase.adjustmentExists D A.periodMod_pos A.endpointMod_pos
        w.template.period_pos (A.coprime _) A.lead q)
      have hd : ((w.template.period.gcd A.endpointMod : ℕ) : ℤ) ∣ a := by
        have hp : w.template.period.gcd A.endpointMod ∣ A.periodMod*A.endpointMod :=
          (Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _)
        exact (by exact_mod_cast hp : ((w.template.period.gcd A.endpointMod : ℕ) : ℤ) ∣
          ((A.periodMod*A.endpointMod : ℕ) : ℤ)).trans hA.2.2.1
      have he : q ≡ q+a [ZMOD ((w.template.period.gcd A.endpointMod : ℕ) : ℤ)] :=
        Int.modEq_iff_dvd.mpr (by simpa only [add_sub_cancel_left] using hd)
      have hChoice := D.stable he
      right
      change q+a ≡ D.choose (q+a) [ZMOD (w.template.period : ℤ)]
      rw [←hChoice]
      exact hA.2.2.2
  have H : ∀ q : ℤ, (A.phase w.template).isStandard q = (F.standard w.template).isStandard q := by
    intro q
    rcases A with ⟨n,b,U,hn,hb,hU,hcop,S⟩
    change b = Be at hBe
    subst b
    rw [eq_of_heq (hPhase w.template)]
  rw [H] at h
  change (F.standard w.template).isStandard (w.phase+(s+A.offset w.template (w.phase+s)))
  rwa [←add_assoc]

theorem standard_normalization (n : ℕ) (U : ℤ) (hn : 0 < n) (hBe : 0 < Be)
    (hU : 0 ≤ U) (hcop : ∀ c : Template α d, n.Coprime c.period)
    (w : ShortStream α d) (s : ℤ) :
    F.Standard w.val ((F.normalization n U hn hBe hU hcop).normalize w.val s) :=
  F.standard_normalize _ rfl (fun _ => HEq.rfl) w s

theorem not_standard_of_legal_minus (early : Finset ℤ)
    (h : ∀ c, d₀ ≤ c.period → ∀ θ ∈ F.legal c, ∀ a ∈ early,
      ¬ (F.standard c).isStandard (θ-a)) (w : ShortStream α d)
    (hlarge : d₀ ≤ w.template.period) {k p : ℤ} (hk : F.Legal w.val k) (hp : p ∈ early) :
    ¬ F.Standard w.val (k-p) := by
  obtain ⟨θ,hθ,he⟩ := (F.legal_iff w k).mp hk
  intro hs
  have hcong : k-p ≡ θ-p-w.phase [ZMOD (w.template.period : ℤ)] := by
    have e := (he.sub_right p).sub_right w.phase
    rwa [show w.phase+k-p-w.phase=k-p by ring] at e
  have H := (F.standard_iff_stream w _).mp ((F.standard_modEq w hcong).mp hs)
  rw [show w.phase+(θ-p-w.phase)=θ-p by ring] at H
  exact h _ hlarge θ hθ p hp H

end TemplatePhases

namespace EarlyScales

variable {E : Type*} [Fintype E] [Fintype α] {K r g m : ℕ}
  {C : EpisodeCompetition.Compact E K r} {j : E → Fin g}
  (S : EarlyScales C g m j)

theorem rejects_shift (v : ℤ → α) (s a : ℤ) :
    S.rejects (shiftStream v a) (s-a) ↔ S.rejects v s := by
  unfold rejects
  apply exists_congr
  intro i
  rw [oneSidedMarkers_translate,show s-a+S.menu.testOffset i+a=s+S.menu.testOffset i by ring]

theorem rejects_phase (w : ShortStream α d) {s y : ℤ}
    (h : w.phase+s ≡ y [ZMOD (w.template.period : ℤ)]) :
    S.rejects w.val s ↔ S.rejects w.template.representative.val y := by
  have h₁ := S.rejects_shift w.val s s
  have h₂ := S.rejects_shift w.template.representative.val y y
  rw [sub_self,w.shift_eq_of_phase_modEq h] at h₁
  rw [sub_self] at h₂
  exact h₁.symm.trans h₂

theorem rejects_of_legal (F : TemplatePhases α d S.periodFloor (2^r))
    (h : ∀ c, S.periodFloor ≤ c.period → ∀ θ ∈ F.legal c, S.rejects c.representative.val θ)
    (w : ShortStream α d) (hlarge : S.periodFloor ≤ w.template.period)
    {s : ℤ} (hs : F.Legal w.val s) : S.rejects w.val s := by
  obtain ⟨θ,hθ,he⟩ := (F.legal_iff w s).mp hs
  exact (S.rejects_phase w he).mpr (h _ hlarge θ hθ)

end EarlyScales

namespace PlacedOuter

variable [Fintype α] {g : ℕ} (P : PlacedOuter α g)

theorem localFault_phase (w : ShortStream α d) {s y : ℤ}
    (h : w.phase+s ≡ y [ZMOD (w.template.period : ℤ)]) :
    P.localFault w.val s ↔ P.localFault w.template.representative.val y := by
  have h₁ := P.localFault_translate w.val s (-s)
  have h₂ := P.localFault_translate w.template.representative.val y (-y)
  have hs : StreamShift.shift w.val (-s) = shiftStream w.val s := by
    funext x; simp [StreamShift.shift,shiftStream]
  have hy : StreamShift.shift w.template.representative.val (-y) =
      shiftStream w.template.representative.val y := by
    funext x; simp [StreamShift.shift,shiftStream]
  rw [add_neg_cancel,hs,w.shift_eq_of_phase_modEq h] at h₁
  rw [add_neg_cancel,hy] at h₂
  exact h₁.symm.trans h₂

theorem localFault_clear_of_legal (F : TemplatePhases α d d₀ Be) (early : Finset ℤ)
    (h : ∀ c, d₀ ≤ c.period → ∀ θ ∈ F.legal c, ∀ z ∈ PhaseChecks early (F.trial c),
      ¬ P.localFault c.representative.val (θ-F.trial c+z))
    (w : ShortStream α d) (hlarge : d₀ ≤ w.template.period)
    {s : ℤ} (hs : F.Legal w.val s) {z : ℤ} (hz : z ∈ PhaseChecks early (F.trial w.template)) :
    ¬ P.localFault w.val (s-F.trial w.template+z) := by
  obtain ⟨θ,hθ,he⟩ := (F.legal_iff w s).mp hs
  have he' := (he.sub_right (F.trial w.template)).add_right z
  rw [show w.phase+s-F.trial w.template+z=w.phase+(s-F.trial w.template+z) by ring] at he'
  exact fun hf => h _ hlarge θ hθ z hz ((P.localFault_phase w he').mp hf)

theorem localFault_clear_of_standard (F : TemplatePhases α d d₀ Be) (early : Finset ℤ)
    (h : ∀ c, d₀ ≤ c.period → ∀ θ ∈ F.legal c, ∀ z ∈ PhaseChecks early (F.trial c),
      ¬ P.localFault c.representative.val (θ-F.trial c+z)) (w : ShortStream α d)
    (hlarge : d₀ ≤ w.template.period) {s p q p' q' : ℤ} (hs : F.Standard w.val s)
    (hp : p ∈ early) (hq : q ∈ early) (hp' : p' ∈ early) (hq' : q' ∈ early) :
    ¬ P.localFault w.val (s+(p-q+(p'-q'))) := by
  have hf := P.localFault_clear_of_legal F early h w hlarge ((F.standard_iff_legal w s).mp hs)
    (z := p-q+(p'-q')) (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(⟨p,hp⟩,⟨q,hq⟩,⟨p',hp'⟩,⟨q',hq'⟩),Finset.mem_univ _,rfl⟩))
  simpa only [add_sub_cancel_right] using hf

theorem localFault_clear_before_legal (F : TemplatePhases α d d₀ Be) (early : Finset ℤ)
    (h : ∀ c, d₀ ≤ c.period → ∀ θ ∈ F.legal c, ∀ z ∈ PhaseChecks early (F.trial c),
      ¬ P.localFault c.representative.val (θ-F.trial c+z)) (w : ShortStream α d)
    (hlarge : d₀ ≤ w.template.period) {s p q q' : ℤ} (hs : F.Legal w.val s)
    (hp : p ∈ early) (hq : q ∈ early) (hq' : q' ∈ early) :
    ¬ P.localFault w.val (s-p+(q-q')) := by
  have hf := P.localFault_clear_of_legal F early h w hlarge hs
    (z := F.trial w.template-p+(q-q')) (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(⟨p,hp⟩,⟨q,hq⟩,⟨q',hq'⟩),Finset.mem_univ _,rfl⟩))
  rwa [show s-F.trial w.template+(F.trial w.template-p+(q-q'))=s-p+(q-q') by ring] at hf

end PlacedOuter

end StarHeight.Params
