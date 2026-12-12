module

public import StarHeight.ParamsClockInstall
public import StarHeight.ParamsSmallWindows

/-! Choose the large common restart length once the finite head is fixed. -/

@[expose] public section

open StarHeight.EpisodeDeep
open scoped BigOperators Classical

namespace StarHeight.Params.EarlyScales.ClockLayout

variable {E α M : Type*} [Fintype E] [Fintype α] [Monoid M] [Fintype M]
  {g K r k : ℕ} {C : EpisodeCompetition.Compact E K r} {j : E → Fin g}
  {S : EarlyScales C g (Fintype.card M) j} {ε : Fin k → ℤ}
  (L : ClockLayout (α := α) S ε)

noncomputable def lead (E : ℤ) : ℤ :=
  L.lag + L.terminalSizes.head α + S.rejectBound α + L.placement.lastOffset + S.earlyEnd + |E| + 1

theorem lead_pos (E : ℤ) : 0 < L.lead E := by
  have hI := S.earlyEnd_nonneg
  have hL := hI.trans L.early_le_lag
  have hO := L.placement.lastOffset_nonneg
  have hH := L.terminalSizes.H_nonneg
  have hw := L.terminalSizes.width_nonneg
  have hs := L.terminalSizes.span_nonneg
  have ho := L.terminalSizes.outerHead_nonneg
  have hR := (Int.natCast_nonneg _).trans (L.terminalSizes.rule α).radius_ge
  have ha : 0 ≤ L.terminalSizes.auxiliary := by unfold TerminalSizes.auxiliary; positivity
  unfold lead TerminalSizes.head TerminalSizes.offset
  positivity

noncomputable def normalization
    (P : TemplatePhases α L.terminalSizes.spacing S.periodFloor (2^r)) (E : ℤ) :
    Normalization α L.terminalSizes.spacing :=
  P.normalization L.final.period (L.lead E) L.final.period_pos (by positivity)
    (L.lead_pos E).le L.coprime_template

noncomputable def separationRadius
    (F : TemplatePhases α L.terminalSizes.spacing S.periodFloor (2^r)) (E : ℤ) : ℤ :=
  1000*(E+(L.normalization F E).bound+L.lag+L.terminalSizes.head α+10*S.margin+
    L.placement.lastOffset+L.terminalSizes.adjustLength+S.rejectBound α+1)

set_option maxHeartbeats 1600000 in
theorem exists_lengths (F : TemplatePhases α L.terminalSizes.spacing S.periodFloor (2^r))
    (E : ℤ) (hE : 0 ≤ E) :
    ∃ (ell : ℕ) (N : ℤ) (y : Fin k → ℤ) (P : Template α L.terminalSizes.spacing → Fin k → ℤ),
      0 < ell ∧ ell.Coprime (2^r) ∧ (ell : ℤ) ≡ 1 [ZMOD (2:ℤ)^r] ∧ L.separationRadius F E < (ell : ℤ) ∧
      let π := (2:ℤ)^r*ell
      let d := L.terminalSizes.spacing
      let U := (L.normalization F E).bound
      let head := L.lag+L.terminalSizes.head α
      S.margin+U+1 ≤ π ∧
      L.terminalSizes.adjustLength+2*S.margin ≤ π ∧
      L.lag+L.placement.lastOffset ≤ 19*π ∧
      head ≤ N-30*π ∧
      1000*π < N ∧
      (L.final.period : ℤ) ∣ N ∧ ((2^r*ell : ℕ) : ℤ) ∣ N ∧ (S.outerMod : ℤ) ∣ N ∧
      (∀ p : ℕ, 0 < p → p ≤ d → ((p*(Fintype.card M).factorial : ℕ) : ℤ) ∣ N) ∧
      (∀ c i, P c i ≡ L.time i [ZMOD (L.final.period : ℤ)] ∧
        P c i ≡ y i [ZMOD (ell : ℤ)] ∧
        P c i ≡ F.trial c [ZMOD ((S.outerMod.lcm (c.period*(Fintype.card M).factorial) : ℕ) : ℤ)] ∧
        28*N < 100*P c i ∧ 100*P c i < 30*N) ∧
      (∀ c i, ¬ CloseMod N (max E (100*π)) (P c i) ∧
        ¬ CloseMod ell (L.separationRadius F E) (P c i)) ∧
      (∀ c c' i j, i ≠ j → ¬ CloseMod N (max E (100*π)) (P c i-P c' j) ∧ ¬ CloseMod ell (L.separationRadius F E) (P c i-P c' j)) ∧
      ∀ c c' a b i j i' j', i ≠ j → i' ≠ j' → (i,j) ≠ (i',j') →
        ¬ CloseMod N (max E (100*π)) ((P c i-P c' j)-(P a i'-P b j')) ∧
        ¬ CloseMod ell (L.separationRadius F E) ((P c i-P c' j)-(P a i'-P b j')) := by
  let U := (L.normalization F E).bound
  let head := L.lag+L.terminalSizes.head α
  let G := L.separationRadius F E
  have hU : 0 ≤ U := by
    unfold U Normalization.bound
    have := (L.normalization F E).lead_nonneg
    positivity
  have hH : 0 ≤ head := by
    have := S.earlyEnd_nonneg.trans L.early_le_lag
    have := L.terminalSizes.H_nonneg
    have := L.terminalSizes.width_nonneg
    have := L.terminalSizes.span_nonneg
    have := L.terminalSizes.outerHead_nonneg
    have := (Int.natCast_nonneg _).trans (L.terminalSizes.rule α).radius_ge
    have haux : 0 ≤ L.terminalSizes.auxiliary := by unfold TerminalSizes.auxiliary; positivity
    unfold head TerminalSizes.head TerminalSizes.offset
    positivity
  have hG : 0 ≤ G := by
    change 0 ≤ 1000*(E+U+L.lag+L.terminalSizes.head α+10*S.margin+
      L.placement.lastOffset+L.terminalSizes.adjustLength+S.rejectBound α+1)
    have hM := S.margin_pos
    have hS := L.placement.lastOffset_nonneg
    have hA : (0 : ℤ) ≤ L.terminalSizes.adjustLength := by positivity
    have hR : (0 : ℤ) ≤ S.rejectBound α := by positivity
    dsimp [head] at hH
    omega
  have hBe : 0 < (2:ℕ)^r := by positivity
  have hτ := Nat.factorial_pos (Fintype.card M)
  obtain ⟨ell,y,N,P,hℓ,hLarge,_,hcop,hmod,hn,hπ,hb,hp,hN,hXL,hP,hR,hPair,hQuad⟩ :=
    exists_restart_scale_dependent L.final.period_pos hBe S.outerMod_pos hτ L.coprime_outerMod
      L.coprime_monoidFactorial L.coprime_spacing (fun c : Template α L.terminalSizes.spacing => c.period)
      (fun c => ⟨c.period_pos,c.period_lt.le⟩) L.time F.trial G (fun e => G+100*((2:ℤ)^r*e)) hG
      (fun e => by positivity)
  have hπ' : (ell : ℤ) ≤ (2:ℤ)^r*ell :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by decide))
  have hMargin := S.margin_pos
  have hL := L.placement.lastOffset_nonneg
  have hA : 0 ≤ (L.terminalSizes.adjustLength : ℤ) := by positivity
  have head_ge : L.lag ≤ head := by
    have := L.terminalSizes.H_nonneg
    have := L.terminalSizes.width_nonneg
    have := L.terminalSizes.span_nonneg
    have := L.terminalSizes.outerHead_nonneg
    have := (Int.natCast_nonneg _).trans (L.terminalSizes.rule α).radius_ge
    have haux : 0 ≤ L.terminalSizes.auxiliary := by unfold TerminalSizes.auxiliary; positivity
    unfold head TerminalSizes.head TerminalSizes.offset
    have hsub : 0 ≤ L.terminalSizes.outerHead + 2*L.terminalSizes.span + 10*L.terminalSizes.H +
        L.terminalSizes.searchWidth + (L.terminalSizes.rule α).r + 1 +
        L.terminalSizes.searchWidth + (L.terminalSizes.rule α).r + L.terminalSizes.auxiliary +
        L.terminalSizes.adjustLength + L.terminalSizes.seedLength + L.terminalSizes.span + 10*L.terminalSizes.H+1 :=
      by positivity
    linarith
  have hEG : E ≤ G := by
    have hm : 0 ≤ (S.rejectBound α : ℤ) := by positivity
    unfold G separationRadius
    change E ≤ 1000*(E+U+L.lag+L.terminalSizes.head α+10*S.margin+
      L.placement.lastOffset+L.terminalSizes.adjustLength+S.rejectBound α+1)
    dsimp [head] at hH
    omega
  refine ⟨ell,N,y,P,hℓ,hcop.of_dvd_right S.outerMod_dvd,?_,hLarge,?_⟩
  · exact hmod.of_dvd (by exact_mod_cast S.outerMod_dvd)
  dsimp only
  change S.margin+U+1 ≤ _ ∧ _
  have hLG : G < (2:ℤ)^r*ell := hLarge.trans_le hπ'
  have hX : 1000*((2:ℤ)^r*ell+(G+100*((2:ℤ)^r*ell))) < N := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hXL
  have hEN : max E (100*((2:ℤ)^r*ell)) ≤ G+100*((2:ℤ)^r*ell) := by
    apply max_le
    · have hπ : 0 ≤ (2:ℤ)^r*ell := by positivity
      omega
    · omega
  refine ⟨by unfold G separationRadius at hLG; omega,by unfold G separationRadius at hLG; omega,
    by unfold G separationRadius at hLG; omega,by unfold G separationRadius at hX; omega,
    by omega,hn,hπ,hb,hp,?_,?_,?_,?_⟩
  · intro c i
    exact hP c i
  · intro c i
    have h₁ := (hP c i).2.2.2.1
    have h₂ := (hP c i).2.2.2.2
    have hPos : 0 < N := by
      have hpos : 0 < (2:ℤ)^r*ell := by positivity
      omega
    have hp : 0 ≤ P c i := by omega
    refine ⟨not_closeMod_of_abs hPos ?_ ?_,?_⟩
    · rw [abs_of_nonneg hp]
      omega
    · rw [abs_of_nonneg hp]
      omega
    · exact fun hy => hR i ((CloseMod.congr (hP c i).2.1).mp hy)
  · intro c c' i j he
    exact ⟨fun h => (hPair c c' i j he).1 (h.mono hEN),
      (hPair c c' i j he).2⟩
  · intro c c' a b i j i' j' h h' hh
    exact ⟨fun hF => (hQuad c c' a b i j i' j' h h' hh).1 (hF.mono hEN),
      (hQuad c c' a b i j i' j' h h' hh).2⟩

end StarHeight.Params.EarlyScales.ClockLayout
