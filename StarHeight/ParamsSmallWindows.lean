module

public import StarHeight.ParamsOuterFault
public import StarHeight.ParamsTemplates
public import StarHeight.ProgramBridge

/-! A small periodic suffix contains every local and terminal search window. -/

@[expose] public section

open OAI.GeneralizedStarHeight LocalMarkers
open StarHeight.EpisodeTerminal
open scoped Classical

namespace StarHeight.Params

variable {α V : Type*} [Fintype α] [AddCommGroup V] {g Be d₀ : ℕ}

namespace TemplatePhases

omit [Fintype α] in
theorem normalization_small {d n : ℕ} {U : ℤ} (P : TemplatePhases α d d₀ Be) (hn : 0 < n)
    (hBe : 0 < Be) (hU : 0 ≤ U) (hcop : ∀ c : Template α d, n.Coprime c.period)
    (hd : d₀ ≤ d) (hall : ∀ c, c.period < d₀ → (P.standard c).all = true)
    {v : ℤ → α} (hv : DeepCross.ShortPeriod d₀ v) (s : ℤ) :
    (P.normalization n U hn hBe hU hcop).normalize v s = s := by
  obtain ⟨q,hq,hq',hper⟩ := hv
  let w : ShortStream α d := ⟨v,⟨q,hq,hq'.trans_le hd,hper⟩⟩
  have hp : w.template.period < d₀ := by
    have hper' : Function.Periodic w.template.representative.val (q : ℤ) := by
      apply (periodic_shiftStream w.phase (q : ℤ)).mp
      rw [w.phase_spec]
      exact hper
    exact (Nat.find_min' (ShortStream.periodExists w.template.representative) ⟨hq,hper'⟩).trans_lt hq'
  exact (P.normalization n U hn hBe hU hcop).normalize_of_standard w s (Or.inl (hall _ hp))

end TemplatePhases

namespace PlacedOuter

variable (P : PlacedOuter α g) (hBe : 0 < Be)
variable (A : Normalization α (P.terminalSizes Be hBe).spacing) (hmod : A.endpointMod = Be)
  (ell N : ℤ) (clock : ℤ →+ V) (W : Set V) (adjust : (ℤ → α) → (ℤ → α) → ℤ)

local notation "C" => P.placement
local notation "Q" => P.placement.scales
local notation "D" => P.terminalSizes Be hBe
local notation "E" => TerminalSizes.withoutContacts (P.terminalSizes Be hBe) α A hmod P.placement.lag ell N clock W P.localFault adjust

theorem small_windows (hsmall : d₀ ≤ (Q).ordinary.spacing)
    (hLag : (C).earlyEnd+(Q).H ≤ (C).lag) (hN : (C).lag+(D).head α ≤ N)
    (hN' : (C).lag+P.lastOffset+(Q).H ≤ N) :
    (∀ s p, p ≤ (C).earlyEnd → ∀ t, |t-s| ≤ (Q).H → ∀ a, |a| ≤ (E).span →
      (E).searches.Visible (s+p) (s+N) ((E).center t+a)) ∧
    ∀ s p, p ≤ (C).earlyEnd → ∀ t, |t-s| ≤ (Q).H → ∀ f v,
      DeepCross.ShortPeriod d₀ v → AgreesOn f v (s+p) (s+N) → ¬ (E).localFault f (t+(E).lag) := by
  have hOuter := P.lastOffset_nonneg
  have hH := (Q).H_nonneg
  refine ⟨?_ ,?_⟩
  · intro s p hp t ht a ha
    apply (D).displaced_search_visible A hmod (C).lag ell N clock W P.localFault adjust
    · change s+p ≤ s+(C).lag+P.lastOffset
      omega
    · omega
    · change |t-s| ≤ 2*(Q).H
      exact ht.trans (by omega)
    · exact ha
  · intro s p hp t ht f v hv he hf
    obtain ⟨q,hq,hq',hper⟩ := hv
    have H := P.localFault_absent_of_short (v := v) ⟨q,hq,hq'.trans_le hsmall,hper⟩ (t+(C).lag)
    apply H
    have ht' := abs_le.mp ht
    exact (P.localFault_congr (t := t+(C).lag) (by omega) (by omega) he).mp hf

/-- Install the five bridge hypotheses for a program built from these windows. -/
theorem program_small_windows {M : Type*} [Monoid M] [Fintype M] {K r N₀ : ℕ}
    (U : EarlyPlan.Program α V M g K r d₀ N₀)
    (hA : U.A = (E)) (hN₀ : N = N₀)
    (hH : U.S.H = (Q).H) (hPos : ∀ p ∈ U.S.positions, p ≤ (C).earlyEnd)
    (hsmall : d₀ ≤ (Q).ordinary.spacing) (hsmall' : d₀ ≤ (D).spacing)
    (hLag : (C).earlyEnd+(Q).H ≤ (C).lag) (hN : (C).lag+(D).head α ≤ N)
    (hN' : (C).lag+P.lastOffset+(Q).H ≤ N)
    (hnorm : ∀ v, DeepCross.ShortPeriod d₀ v → ∀ s, A.normalize v s = s) :
    U.SmallWindows := by
  have hW := P.small_windows hBe A hmod ell N clock W adjust hsmall hLag hN hN'
  have hSpan : 0 ≤ (E).span := P.lastOffset_nonneg
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_⟩
  · rw [EarlyPlan.Program.E,hA]
    change d₀ ≤ (D).spacing
    exact hsmall'
  · rw [EarlyPlan.Program.E,hA]
    change 0 ≤ (E).span
    exact hSpan
  · intro s p hp t ht a ha
    rw [EarlyPlan.Program.E,hA] at ha ⊢
    change |a| ≤ (E).span at ha
    change (E).searches.Visible (s+p) (s+N₀) ((E).center t+a)
    rw [←hN₀]
    exact hW.1 s p (hPos p hp) t (hH ▸ ht) a ha
  · intro s p hp t ht f v hv he
    rw [EarlyPlan.Program.E,hA]
    change ¬ (E).localFault f (t+(E).lag)
    exact hW.2 s p (hPos p hp) t (hH ▸ ht) f v hv (by rwa [hN₀])
  · intro v hv s
    rw [EarlyPlan.Program.E,hA]
    change A.normalize v s = s
    exact hnorm v hv s

end PlacedOuter

end StarHeight.Params
