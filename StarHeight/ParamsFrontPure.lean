module

public import StarHeight.ParamsPhaseProperties
public import StarHeight.FrontPath

/-! Pure heads and the disagreement clock at a legal rotation. -/

@[expose] public section

open OAI.GeneralizedStarHeight LocalMarkers
open StarHeight.EpisodeTerminal StarHeight.EarlyPlan
open scoped Classical

namespace StarHeight.Params

variable {α V M : Type*} [Fintype α] [Fintype M] [AddCommGroup V] {g K r d d₀ Be : ℕ}

omit [Fintype α] in
theorem periodic_of_dvd {v : ℤ → α} {p N : ℤ} (hp : Function.Periodic v p) (hd : p ∣ N) :
    Function.Periodic v N := by
  obtain ⟨a,rfl⟩ := hd
  simpa [zsmul_eq_mul,mul_comm] using hp.zsmul a

omit [Fintype α] in
theorem shortPeriod_iff_template (v : ShortStream α d) :
    DeepCross.ShortPeriod d₀ v.val ↔ v.template.period < d₀ := by
  constructor
  · rintro ⟨q,hq,hd,hv⟩
    have hp : Function.Periodic v.template.representative.val (q : ℤ) := by
      apply (periodic_shiftStream v.phase _).mp
      rwa [v.phase_spec]
    exact (Nat.find_min' (ShortStream.periodExists v.template.representative) ⟨hq,hp⟩).trans_lt hd
  · intro h
    refine ⟨v.template.period,v.template.period_pos,h,?_⟩
    rw [←v.phase_spec]
    exact (periodic_shiftStream v.phase _).mpr v.template.representative.periodic

omit [Fintype α] in
theorem normalization_clock_dvd (A : Normalization α d) (v : ℤ → α) (s : ℤ) :
    (A.periodMod : ℤ) ∣ A.normalize v s-s := by
  unfold Normalization.normalize
  split
  · rename_i h
    let w : ShortStream α d := ⟨v,h⟩
    change _ ∣ s+A.offset w.template (w.phase+s)-s
    rw [add_sub_cancel_left]
    unfold Normalization.offset StandardPhase.displacement
    split
    · exact dvd_zero _
    · have H := (Classical.choose_spec (StandardPhase.adjustmentExists (A.phase w.template)
        A.periodMod_pos A.endpointMod_pos w.template.period_pos (A.coprime _) A.lead (w.phase+s))).2.2.1
      exact (by exact_mod_cast dvd_mul_right A.periodMod A.endpointMod :
        (A.periodMod : ℤ) ∣ ((A.periodMod*A.endpointMod : ℕ) : ℤ)).trans H
  · simp

omit [Fintype α] in
theorem head_start_from_pure (S : Scheme α M g K r) (A : Parameters α V)
    {f v : ℤ → α} {s l b : ℤ}
    (hP : DeepCross.ShortPeriod A.searches.d v) (hAg : AgreesOn f v l b)
    (hSpan : 0 ≤ A.span)
    (hVisible : ∀ t, |t-s| ≤ S.H → ∀ a, |a| ≤ A.span → A.searches.Visible l b (A.center t+a))
    (hFault : ∀ t, (t = s ∨ ∃ p ∈ S.positions, ∃ q ∈ S.positions, t = s+p-q) →
      ¬ A.localFault f (t+A.lag)) : FrontVeto.Start (S.terminal A) f v s := by
  have hV : A.searches.Visible l b (A.center s) := by
    simpa only [sub_self,abs_zero,add_zero] using
      hVisible s (by simpa only [sub_self,abs_zero] using S.nonneg) 0 (by simpa only [abs_zero] using hSpan)
  have hM := DeepPure.physical_terminal_returns hP hV hAg
  have hSeed : A.seed f (A.center s) = some v :=
    A.seed_spec.mpr ⟨hP,fun i hi hi' => hAg i (hV.2.2.1.trans hi) (hi'.trans_le hV.2.2.2)⟩
  have hGood : ¬ A.headFault f s := DeepPure.pure_head_no_fault hP hSpan
    (hVisible s (by simpa only [sub_self,abs_zero] using S.nonneg)) hAg (hFault s (Or.inl rfl))
  have hContact : S.contact A f s = none := by
    cases he : S.contact A f s with
    | none => rfl
    | some x =>
      obtain ⟨hpos,hs⟩ := selectedContact_some he
      have hpos' : x.1-x.2 ∈ S.positions := hs.passes.offset
      have hr : x.2 = s+(x.1-s)-(x.1-x.2) := by ring
      have ht := S.diameter _ hpos _ hpos'
      rw [show x.1-s-(x.1-x.2)=x.2-s by ring] at ht
      have hClear := hFault x.2 (Or.inr ⟨_,hpos,_,hpos',hr⟩)
      have he' : A.headFault f x.2 := hs.passes.eligible
      exact (DeepPure.pure_head_no_fault hP hSpan (hVisible x.2 ht) hAg hClear he').elim
  refine ⟨hM.1,hM.2,hSeed,hGood,?_⟩
  rw [S.contact_value A f s,hContact]
  rfl

namespace TemplatePhases

variable (F : TemplatePhases α d d₀ Be)

omit [Fintype α] in
theorem legal_rotation (v : ShortStream α d) {k : ℤ} (h : F.Legal v.val k) :
    v.shift k ∈ F.rotations v.template := by
  obtain ⟨θ,hθ,he⟩ := (F.legal_iff v k).mp h
  exact Finset.mem_image.mpr ⟨θ,hθ,(Subtype.ext (v.shift_eq_of_phase_modEq he)).symm⟩

omit [Fintype α] in
theorem disagreement_of_legal {v u : ShortStream α d} {k q : ℤ}
    (hv : F.Legal v.val k) (hu : F.Legal u.val k)
    (h : MarkerSearch.FirstAfter {i | v.val i ≠ u.val i} k q) :
    q-k ∈ F.disagreementLengths v.template u.template := by
  let v' := v.shift k
  let u' := u.shift k
  have hne : v' ≠ u' := by
    intro he
    have h' := congrArg (fun w : ShortStream α d => w.val (q-k)) he
    change v.val (q-k+k) = u.val (q-k+k) at h'
    exact h.1 (by simpa only [sub_add_cancel] using h')
  have hlag : ((v'.commonPrefix u' : ℕ) : ℤ) = q-k := by
    have hs := v'.commonPrefix_spec u' hne
    have hp : (0 : ℤ) ≤ q-k := sub_nonneg.mpr h.2.1
    have ht : ((q-k).toNat : ℤ) = q-k := Int.toNat_of_nonneg hp
    apply le_antisymm
    · by_contra hn
      have hlt : (q-k).toNat < v'.commonPrefix u' := by omega
      have he := hs.2 _ hlt
      change v.val (((q-k).toNat : ℤ)+k) = u.val (((q-k).toNat : ℤ)+k) at he
      exact h.1 (by rwa [ht,sub_add_cancel] at he)
    · by_contra hn
      apply hs.1
      change v.val (((v'.commonPrefix u' : ℕ) : ℤ)+k) = u.val (((v'.commonPrefix u' : ℕ) : ℤ)+k)
      by_contra hn'
      have hc : (0 : ℤ) ≤ (v'.commonPrefix u' : ℤ) := by positivity
      have hb := h.2.2 _ hn' (by omega)
      omega
  rw [←hlag]
  exact F.commonPrefix_mem (F.legal_rotation v hv) (F.legal_rotation u hu) hne

end TemplatePhases

end StarHeight.Params
