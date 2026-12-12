module

public import StarHeight.DeepNormalization
public import StarHeight.DeepGrid

@[expose] public section

namespace StarHeight.DeepPure

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeTerminal EpisodeTerminal.Parameters DeepCross DeepStop

variable {α V : Type*} [AddCommGroup V]
variable {A : Parameters α V} {f v : ℤ → α} {s l b : ℤ}

theorem short_period_no_markers (hv : ShortPeriod A.searches.d v) :
    A.searches.rule.markers v = ∅ := by
  obtain ⟨p, hp, hpd, hPer⟩ := hv
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro q hq
  have he : (fun i => v (i + (p : ℤ))) = v := funext hPer
  have hq₁ : q + (p : ℤ) ∈ A.searches.rule.markers v :=
    (A.searches.rule.translate v p q).mp (he.symm ▸ hq)
  have hSep := A.searches.rule.separated v q hq (q + p) hq₁ (by omega)
  have hAbs : |q - (q + (p : ℤ))| = p := by rw [show q - (q + (p : ℤ)) = -(p : ℤ) by omega]; simp
  omega

theorem pure_terminal_returns (hv : ShortPeriod A.searches.d v) (z : ℤ) :
    A.searches.small v z = none ∧ A.searches.large v z = none := by
  have hNone : ∀ x, x ∉ A.searches.rule.markers v := by simp [short_period_no_markers hv]
  exact ⟨(EndSearch.search_none A.searches.B_pos A.searches.S_nonneg).mpr
    (fun m hm => hNone m hm.1),
    (EndSearch.search_none A.searches.B_pos A.searches.S_nonneg).mpr
      (fun m hm => hNone m hm.1)⟩

theorem physical_terminal_returns (hv : ShortPeriod A.searches.d v) {z : ℤ}
    (hVis : A.searches.Visible l b z) (hAg : AgreesOn f v l b) :
    A.searches.small f z = none ∧ A.searches.large f z = none := by
  obtain ⟨hSm, hLg⟩ := A.searches.searches_congr hVis hAg
  obtain ⟨hv₁, hv₂⟩ := pure_terminal_returns hv z
  exact ⟨hSm.trans hv₁, hLg.trans hv₂⟩

/-- On a pure short template all terminal-marker tests vanish. The only
head condition left to check is the local-phase test. -/
theorem pure_head_no_fault (hv : ShortPeriod A.searches.d v)
    (hSpan : 0 ≤ A.span) (hVis : ∀ t, |t| ≤ A.span → A.searches.Visible l b (A.center s + t))
    (hAg : AgreesOn f v l b) (hLocal : ¬ A.localFault f (s + A.lag)) :
    ¬ A.headFault f s := by
  have hp := physical_terminal_returns hv
    (show A.searches.Visible l b (A.center s) from by
      simpa only [abs_zero, add_zero] using hVis 0 (by simpa only [abs_zero] using hSpan)) hAg
  have hη : A.η f s = none := hp.1
  have hζ : A.ζ f s = none := hp.2
  have hZ : ¬ A.terminalUnstable f s := by
    rintro (⟨t, _, ht, hne⟩ | ⟨t, _, ht, hne⟩)
    · exact hne (hp.1.trans (physical_terminal_returns hv (hVis t ht) hAg).1.symm)
    · exact hne (hp.2.trans (physical_terminal_returns hv (hVis t ht) hAg).2.symm)
  intro hHead
  rcases hHead with h | h | ⟨m, hm, _⟩ | ⟨m, hm, _⟩
  · exact hZ h
  · exact hLocal h
  · rw [hη] at hm
    cases hm
  · rw [hζ] at hm
    cases hm

theorem standard_head_from_pure (hv : ShortPeriod A.searches.d v)
    (hSpan : 0 ≤ A.span) (hVis : ∀ t, |t| ≤ A.span → A.searches.Visible l b (A.center s + t))
    (hAg : AgreesOn f v l b) (hLocal : ¬ A.localFault f (s + A.lag))
    (hNorm : A.normalize v s = s) (hContact : A.contactBase f s = none) :
    StandardHead A f v s := by
  have hV : A.searches.Visible l b (A.center s) := by
    simpa only [abs_zero, add_zero] using hVis 0 (by simpa only [abs_zero] using hSpan)
  have hp := physical_terminal_returns hv hV hAg
  have hSeed := A.seed_spec.mpr ⟨hv, fun i hi hi' =>
    hAg i (hV.2.2.1.trans hi) (hi'.trans_le hV.2.2.2)⟩
  exact ⟨hp.1, hp.2, hSeed, hNorm, pure_head_no_fault hv hSpan hVis hAg hLocal, hContact⟩

end StarHeight.DeepPure
