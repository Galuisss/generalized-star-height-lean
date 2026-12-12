module

public import StarHeight.Program
public import StarHeight.DeepDisagreementTrace

@[expose] public section

namespace StarHeight.EarlyPlan.Program

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint
open DeepStop DeepTracking DeepHead DeepGridTrajectory
open scoped Classical

variable {α W M : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N : ℕ}
  (P : Program α W M g K r d N) {f v : ℤ → α} {s q e b : ℤ}

theorem no_source_of_short_absorb (h : ShortAbsorb P.E f s) : ¬ P.source f s := by
  rintro ⟨hr, hh, _, _⟩
  rcases h with hex | ⟨_, hHead⟩
  · exact Bool.false_ne_true (hr.symm.trans hex.1)
  · exact hh hHead

private theorem moved_disagreement {z : ℤ}
    (hF : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q)
    (hz : s ≤ z) (hzc : P.E.center z ≤ q) (he : q < e) :
    mismatch f v (P.E.center z) e = some q := by
  have hc : P.E.center s ≤ P.E.center z := by unfold Parameters.center; omega
  have hn : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center z) q :=
    ⟨hF.1, hzc, fun i hi hil => hF.2.2 i hi (hc.trans hil)⟩
  rw [DeepCross.first_mismatch_from_disagreement hn, ite_eq_left he]

/-- Every candidate target of a source in the consumed portion is strictly
before the stopping boundary. This includes the stop immediately before a
short overrun, where the discrepancy itself has not been consumed. -/
theorem deep_clear_at_disagreement (hclear : P.clear f e s) (hsb : s ≤ b)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q) (hqEnd : q < e)
    {G : ℤ} (hGap : G < P.E.scale.restartLength - 20 * P.E.scale.width)
    (hG : 0 ≤ G) (hStop : q < b ∨ q - b ≤ G)
    (hTrace : ∀ z, P.run.Reach f z → s ≤ z → z < b →
      (P.E.seed f (P.E.center z) = some v ∧ P.E.center z ≤ q) ∨ ShortAbsorb P.E f z) :
    P.clear f e b := by
  apply Delayed.clear_after _ _ _ hclear hsb
  intro z hz hzs hzb t ht
  rcases hTrace z hz hzs hzb with ⟨hSeed, hCenter⟩ | hShort
  · unfold post
    refine dite_eq_right (fun ⟨q', h⟩ => ?_)
    obtain ⟨_, u, hu, hq', _, hLow, _⟩ := h
    have hvu := Option.some.inj (hSeed.symm.trans hu)
    subst u
    have he' := P.moved_disagreement hq hzs hCenter hqEnd
    have hqq := Option.some.inj (he'.symm.trans hq')
    subst q'
    have hLower : P.E.scale.restartLength - 20 * P.E.scale.width ≤ q - t :=
      (DeepActual.upper_ge_minimum P.geometry.bounds _).trans hLow
    rcases hStop with h | h <;> omega
  · exact P.no_post (P.no_source_of_short_absorb hShort) _ _ _

/-- With no disagreement in the rest of the word, an aligned seed at every
consumed origin excludes all new delayed terms. -/
theorem deep_clear_uninterrupted (hclear : P.clear f e s) (hse : s ≤ e)
    (hPure : AgreesOn f v (P.E.center s) e)
    (hTrace : ∀ z, P.run.Reach f z → s ≤ z → z < e →
      P.E.seed f (P.E.center z) = some v) :
    P.clear f e e := by
  apply Delayed.clear_after _ _ _ hclear hse
  intro z hz hzs hze t ht
  unfold post
  refine dite_eq_right (fun ⟨q, h⟩ => ?_)
  obtain ⟨_, u, hu, hq, _⟩ := h
  have hSeed := hTrace z hz hzs hze
  have hvu := Option.some.inj (hSeed.symm.trans hu)
  subst u
  have hc : P.E.center s ≤ P.E.center z := by unfold Parameters.center; omega
  have hNone : mismatch f v (P.E.center z) e = none :=
    mismatch_none_of_agrees (fun i hi => hPure i (hc.trans hi))
  rw [hNone] at hq
  cases hq

theorem deep_clear_at_wordEnd {offset I : ℤ} {Δ : Set ℤ}
    {legal : (ℤ → α) → ℤ → Prop} {contact : Option ℤ} {middle : Bool}
    (S : Sender P.E f v legal Δ I s offset contact middle)
    (hStart : P.run.Reach f s) (hclear : P.clear f e s) (hse : s ≤ e)
    (hPure : AgreesOn f v (P.E.center s) e)
    (n : ℕ) (he : e = (data P.E f v s contact).base + (n : ℤ) * P.E.scale.restartLength)
    (hn : 0 < n)
    (hStd : ∀ j : ℕ, 0 < j → j < n →
      StandardHead P.E f v ((data P.E f v s contact).base + (j : ℤ) * P.E.scale.restartLength)) :
    P.clear f e e := by
  apply P.deep_clear_uninterrupted hclear hse hPure
  rw [he] at hPure
  exact fun z hz hzs hze => consumed_before_grid P.geometry.bounds S P.long n hn hPure hStd
    hStart z hz hzs (he ▸ hze)


/-- The half-open window for a delayed target contains only the grid origin
of the episode with the disagreement. -/
theorem target_on_disagreement_grid {base z t pivot : ℤ} {j : ℕ}
    (hWidth : 24 * P.E.scale.width < P.E.scale.restartLength)
    (hAligned : DeepDisagreementTrace.Aligned P.E f v s base q z)
    (hBase : P.source f s → P.E.normalize v s = base)
    (hz : s ≤ z)
    (hPivot : pivot = base + (j : ℤ) * N)
    (hQ : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q)
    (he : q < e) (hLo : pivot ≤ q) (hHi : q < pivot + N + 4 * P.E.scale.width)
    {q' : ℤ} (hTarget : P.targets f e z t q') : t = pivot ∧ q' = q := by
  obtain ⟨hSrc, u, hu, hqu, ⟨n, _, hn⟩, hBand, hStop⟩ := hTarget
  have huv := Option.some.inj (hu.symm.trans hAligned.seed)
  subst u
  have hqq := Option.some.inj (hqu.symm.trans (P.moved_disagreement hQ hz hAligned.before he))
  subst q'
  have ht : ∃ m : ℕ, t = base + (m : ℤ) * N := by
    rcases hAligned.phase with rfl | ⟨i, hi, hZ, hNorm⟩
    · exact ⟨n, (hBase hSrc) ▸ hn⟩
    · exact ⟨i + n, by
        have hLen : P.E.scale.restartLength = N := P.length
        rw [hn, hNorm, hZ, hLen]
        push_cast
        ring⟩
  obtain ⟨m, hm⟩ := ht
  have hB : P.E.scale.restartLength - 20 * P.E.scale.width ≤ q - t :=
    (DeepActual.upper_ge_minimum P.geometry.bounds _).trans hBand
  have hN : P.E.scale.restartLength = N := P.length
  have hπ : 0 < P.E.scale.width := (show P.E.Bounds from P.geometry.bounds).width_pos _
  unfold Scale.stop at hStop
  refine ⟨?_, rfl⟩
  rcases lt_trichotomy m j with h | rfl | h
  · have hle : ((m : ℤ) + 1) * N ≤ (j : ℤ) * N := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    rw [add_mul, one_mul] at hle
    omega
  · omega
  · have hle : ((j : ℤ) + 1) * N ≤ (m : ℤ) * N := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    rw [add_mul, one_mul] at hle
    omega

/-- At the actual disagreement origin, the incoming sum is the contribution
of the sender once the corrections from completely pure intervening heads
have vanished. -/
theorem deep_delivered {pivot : ℤ} (hs : P.run.Reach f s) (hsp : s < pivot)
    (hc : P.clear f e s)
    (hPure : ∀ z, P.run.Reach f z → s < z → z < pivot →
      P.post f e (P.run.record f) z pivot = 0) :
    Delayed.sum P.E f (P.post f e (P.run.record f)) pivot =
      P.post f e (P.run.record f) s pivot :=
  Delayed.delivered _ _ _ hc hs (Run.reachable_nonneg hs) hsp hPure

theorem deep_stop_clears {offset I : ℤ} {Δ : Set ℤ} {legal : (ℤ → α) → ℤ → Prop}
    {contact : Option ℤ} {middle : Bool} (S : Sender P.E f v legal Δ I s offset contact middle)
    {G available : ℤ} (hG : 0 ≤ G) (hGap : G < P.E.scale.restartLength - 20 * P.E.scale.width)
    (hP : 0 ≤ offset) (hWhole : P.run.Reach f e) (hStart : P.run.Reach f s)
    (hs : s < e) (hsb : s ≤ b) (hclear : P.clear f e s)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q) (hqEnd : q < e)
    (hCenter : P.E.center s - s ≤ G)
    (hStd : ∀ j : ℕ, 0 < j →
      (data P.E f v s contact).base + (j : ℤ) * P.E.scale.restartLength + G ≤ q →
      StandardHead P.E f v ((data P.E f v s contact).base + (j : ℤ) * P.E.scale.restartLength))
    (F : Fields) (hRow : F.row = (data P.E f v s contact).row) (hMid : F.middle = middle)
    (hShift : F.row ≠ .marked → F.normalizedShift = (data P.E f v s contact).base - P.E.normalize v s)
    (hShiftBound : F.normalizedShift ≤ P.E.scale.width)
    (hMarked : F.row = .marked → P.E.normalize v s - 4 * P.E.scale.width ≤ (data P.E f v s contact).base)
    (j : ℕ)
    (hRoom : (data P.E f v s contact).base + (j : ℤ) * P.E.scale.restartLength + offset + G ≤ q)
    {next : ℤ → Prop} {kind : Kind}
    (hStop : Stops P.E f F ((data P.E f v s contact).base + (j : ℤ) * P.E.scale.restartLength)
      G available next (some q) kind b) :
    P.run.Reach f b ∧ P.clear f e b := by
  have hBounds : P.E.Bounds := P.geometry.bounds
  have hWidth := hBounds.width_pos _
  obtain ⟨hReached, hStop', hTrace⟩ := DeepDisagreementTrace.consumed_at_disagreement
    hBounds S P.long hG (by omega) hP hWhole hStart hs hq hqEnd hCenter
    hStd F hRow hMid hShift hShiftBound hMarked j hRoom hStop
  refine ⟨hReached, P.deep_clear_at_disagreement hclear hsb hq hqEnd hGap hG ?_ ?_⟩
  · exact hStop'.imp_right And.right
  · intro z hz hsz hzb
    exact (hTrace z hz hsz hzb).imp_left (fun h => ⟨h.seed, h.before⟩)

theorem deep_end_clears {offset I : ℤ} {Δ : Set ℤ}
    {legal : (ℤ → α) → ℤ → Prop} {contact : Option ℤ} {middle : Bool}
    (S : Sender P.E f v legal Δ I s offset contact middle)
    (hStart : P.run.Reach f s) (hclear : P.clear f e s) (hse : s ≤ e)
    (hPure : AgreesOn f v (P.E.center s) e)
    {G : ℤ} (j : ℕ) (F : Fields) {next : ℤ → Prop}
    (hStop : Stops P.E f F ((data P.E f v s contact).base + (j : ℤ) * P.E.scale.restartLength)
      G e next none .noDisagreement b)
    (hStd : ∀ i : ℕ, 0 < i → i ≤ j →
      StandardHead P.E f v ((data P.E f v s contact).base + (i : ℤ) * P.E.scale.restartLength)) :
    b = e ∧ P.clear f e e := by
  cases hStop with
  | endOfWord h =>
    refine ⟨rfl, P.deep_clear_at_wordEnd S hStart hclear hse hPure (j+1) ?_ (by omega) ?_⟩
    · push_cast
      rw [add_mul, one_mul]
      omega
    · exact fun i hi hi' => hStd i hi (by omega)

end StarHeight.EarlyPlan.Program
