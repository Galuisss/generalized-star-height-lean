module

public import StarHeight.ParamsResidues
public import StarHeight.ParamsPhaseProperties

/-! Translate the prescribed phases by the physical deep offsets. -/

@[expose] public section

open scoped Classical

namespace StarHeight.Params.TemplatePhases

variable {α : Type*} {d d₀ Be : ℕ} (F : TemplatePhases α d d₀ Be)

theorem legal_modEq (v : ShortStream α d) {s t : ℤ}
    (h : s ≡ t [ZMOD (v.template.period : ℤ)]) :
    F.Legal v.val s ↔ F.Legal v.val t := by
  rw [F.legal_iff,F.legal_iff]
  have h' := h.add_left v.phase
  exact exists_congr fun θ => and_congr_right fun _ =>
    ⟨fun hx => h'.symm.trans hx,fun hx => h'.trans hx⟩

end StarHeight.Params.TemplatePhases

namespace StarHeight.Params.EarlyScales.Concrete

variable {α M : Type*} [Fintype α] [Monoid M] [Fintype M]
  {g K r k : ℕ}
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j} {ε : Fin k → ℤ}
  {T : FreeMonoid α →* M} {E : ℤ} (B : Concrete S ε T E)

theorem offset_phase (c : Template α B.clocks.terminalSizes.spacing) (i : Fin k) :
    B.offsets c i ≡ B.phases.trial c [ZMOD (c.period : ℤ)] := by
  have hd : c.period ∣ S.outerMod.lcm (c.period*(Fintype.card M).factorial) :=
    (dvd_mul_right _ _).trans (Nat.dvd_lcm_right _ _)
  exact (B.offset_actual c i).2.2.1.of_dvd (by exact_mod_cast hd)

theorem legal_after_offset (v : ShortStream α B.clocks.terminalSizes.spacing) {s : ℤ}
    (h : B.phases.Standard v.val s) (i : Fin k) :
    B.phases.Legal v.val (s+B.offsets v.template i) := by
  have hLegal := (B.phases.standard_iff_legal v s).mp h
  exact (B.phases.legal_modEq v ((B.offset_phase v.template i).add_left s)).mpr hLegal

theorem offset_from_normalized (v : ShortStream α B.clocks.terminalSizes.spacing) (s : ℤ) (i : Fin k) :
    B.phases.Legal v.val ((B.clocks.normalization B.phases E).normalize v.val s+B.offsets v.template i) :=
  B.legal_after_offset v (B.phases.standard_normalize (B.clocks.normalization B.phases E)
    rfl (fun _ => HEq.rfl) v s) i

theorem localFault_lag_equivalent (v : ShortStream α B.clocks.terminalSizes.spacing) (s : ℤ) :
    B.clocks.placement.localFault v.val (s+B.clocks.lag) ↔ B.clocks.placement.localFault v.val s := by
  have hPer : Function.Periodic v.val (v.template.period : ℤ) := by
    rw [←v.phase_spec]
    exact (periodic_shiftStream v.phase _).mpr v.template.representative.periodic
  obtain ⟨j,hj⟩ := B.clocks.lag_periods v.template.period v.template.period_pos v.template.period_lt.le
  have hp : Function.Periodic v.val B.clocks.lag := by
    rw [hj]
    simpa [zsmul_eq_mul,mul_comm] using hPer.zsmul j
  have he : OAI.GeneralizedStarHeight.StreamShift.shift v.val B.clocks.lag = v.val := by
    funext i
    simpa only [OAI.GeneralizedStarHeight.StreamShift.shift,sub_add_cancel] using
      (hp (i-B.clocks.lag)).symm
  have h := B.clocks.placement.localFault_translate v.val s B.clocks.lag
  rwa [he] at h

end StarHeight.Params.EarlyScales.Concrete
