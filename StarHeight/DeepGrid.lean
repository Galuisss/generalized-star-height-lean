module

public import StarHeight.DeepBoundary
public import StarHeight.DeepPads

@[expose] public section

namespace StarHeight.DeepTracking

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint DeepStop DeepHead

variable {α V : Type*} [AddCommGroup V]
variable {A : Parameters α V} {f v : ℤ → α} {origin s q : ℤ}
variable {offset I : ℤ} {Δ : Set ℤ} {legal : (ℤ → α) → ℤ → Prop}
variable {contact : Option ℤ} {middle : Bool}

theorem first_restart_of_horizons (H : Sender A f v legal Δ I s offset contact middle)
    (hNorm : AgreesOn f v (A.center s) (A.normalize v s + A.scale.stop))
    (hBase : AgreesOn f v (A.center s) ((data A f v s contact).base + A.scale.stop)) :
    (A.evaluate f s).regular = false ∧
      (A.evaluate f s).ending = (data A f v s contact).base + A.scale.restartLength := by
  have hn : A.nextMismatch f v (A.center s) (A.normalize v s) = none := mismatch_none_of_agrees hNorm
  have hb : A.nextMismatch f v (A.center s) (data A f v s contact).base = none := mismatch_none_of_agrees hBase
  have hEval : A.evaluate f s = A.restart f s v (A.normalize v s) := by
    simp [Parameters.evaluate, H.no_marker, H.seed, Parameters.unmarked, hn]
  rw [hEval]
  refine ⟨rfl, ?_⟩
  change A.scale.restartEnd (A.restart f s v (A.normalize v s)).base
    (A.nextMismatch f v (A.center s) (A.restart f s v (A.normalize v s)).base) = _
  rw [same_restart_base H, hb]
  rfl

theorem sender_base_range (B : A.Bounds) (H : Sender A f v legal Δ I s offset contact middle) :
    s - 5 * A.scale.width ≤ (data A f v s contact).base ∧
      (data A f v s contact).base ≤ s + A.scale.width := by
  cases h : contact with
  | none =>
    have hN := B.normalization v s
    have hU := B.bound_le_width
    have hw := B.width_pos A
    simpa only [data_plain] using And.intro (by omega : s - 5 * A.scale.width ≤ A.normalize v s)
      (by omega : A.normalize v s ≤ s + A.scale.width)
  | some c =>
    have he := H.contact_base
    rw [h] at he
    exact B.contact f s _ he

/-- Every complete turn before the first disagreement supplies a true
boundary of the skipped parsing, after the sender's original episode. -/
theorem grid_reaches (B : A.Bounds) (H : Sender A f v legal Δ I s offset contact middle)
    (hN : 11 * A.scale.width < A.scale.restartLength)
    (hStart : Boundaries A f origin s)
    (n : ℕ) (hn : 0 < n)
    (hPure : AgreesOn f v (A.center s) ((data A f v s contact).base + (n : ℤ) * A.scale.restartLength))
    (hStd : ∀ j : ℕ, 0 < j → j < n →
      StandardHead A f v ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength)) :
    Boundaries A f origin ((data A f v s contact).base + (n : ℤ) * A.scale.restartLength) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let base := (data A f v s contact).base
  let N := A.scale.restartLength
  change AgreesOn f v (A.center s) (base + ((i + 1 : ℕ) : ℤ) * N) at hPure
  have hRange := sender_base_range B H
  have hNorm := B.normalization v s
  have hπ := B.width_pos A
  have hPositive : 0 < N := by dsimp [N]; omega
  have hFull : base + N ≤ base + ((i + 1 : ℕ) : ℤ) * N := by
    have hm := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ (i + 1 : ℕ) by omega) hPositive.le
    omega
  have hFull' : s < base + N := by dsimp [base, N]; omega
  have hStop : A.scale.stop ≤ N := by dsimp [Scale.stop, N]; omega
  have hStopNorm : A.normalize v s + A.scale.stop ≤ base + N := by dsimp [Scale.stop, base, N]; omega
  have hRestart := first_restart_of_horizons H
    (fun z hz hz' => hPure z hz (hz'.trans_le (hStopNorm.trans hFull)))
    (fun z hz hz' => hPure z hz (by change z < base + A.scale.stop at hz'; omega))
  have hFirst : Boundaries A f origin (base + N) :=
    hStart.advance (.inl hRestart.1) hRestart.2 hFull'
  apply track_standard hPositive hFirst i
    (fun j hj => hStd (j + 1) (by omega) (by omega))
  intro j hj z hz hz'
  have hj' : ((j + 1 : ℕ) : ℤ) ≤ i := by omega
  have hMul₁ := mul_le_mul_of_nonneg_right hj' hPositive.le
  have hMul₂ := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ (j + 1 : ℕ) by omega) hPositive.le
  have hEq : ((i + 1 : ℕ) : ℤ) * N = (i : ℤ) * N + N := by push_cast; ring
  change A.center (base + ((j + 1 : ℕ) : ℤ) * N) ≤ z at hz
  change z < base + ((j + 1 : ℕ) : ℤ) * N + A.scale.stop at hz'
  apply hPure _ _ _
  · unfold Parameters.center at *
    omega
  · omega

/-- Matching padding through a sending cut extends its original pure seed
through the real start reached after the blocks. -/
theorem grid_reaches_after_padding (B : A.Bounds)
    (H : Sender A f v legal Δ I s offset contact middle)
    (hN : 11 * A.scale.width < A.scale.restartLength) (hP : 0 ≤ offset)
    (hStart : Boundaries A f origin s) (n : ℕ) (hn : 0 < n)
    (hMatched : ∀ j : ℕ, j < n →
      AgreesOn f v ((data A f v s contact).base + offset + (j : ℤ) * A.scale.restartLength)
        ((data A f v s contact).base + offset + ((j + 1 : ℕ) : ℤ) * A.scale.restartLength))
    (hStd : ∀ j : ℕ, 0 < j → j < n →
      StandardHead A f v ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength)) :
    Boundaries A f origin ((data A f v s contact).base + (n : ℤ) * A.scale.restartLength) := by
  have hPad := DeepPads.agrees_on_blocks n hMatched
  apply grid_reaches B H hN hStart n hn _ hStd
  intro z hz hz'
  by_cases h : z < (data A f v s contact).base + offset
  · exact H.continuation z hz h
  · exact hPad z (le_of_not_gt h) (by omega)


/-- An uninterrupted continuation to the end of the skipped word ends on
the same restart grid as the first sender's normalized base. -/
private theorem grid_at_wordEnd_bounded (B : A.Bounds) (H : Sender A f v legal Δ I s offset contact middle)
    (hN : 11 * A.scale.width < A.scale.restartLength) {e : ℤ}
    (hWhole : Boundaries A f s e) (hWord : s < e)
    (hPure : AgreesOn f v (A.center s) e)
    (hStd : ∀ j : ℕ, 0 < j →
      (data A f v s contact).base + (j : ℤ) * A.scale.restartLength < e →
      (data A f v s contact).base + (j : ℤ) * A.scale.restartLength + A.scale.stop ≤ e →
      StandardHead A f v ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength)) :
    ∃ n : ℕ, 0 < n ∧ e = (data A f v s contact).base + (n : ℤ) * A.scale.restartLength := by
  obtain ⟨n, hn, hSkip⟩ := hWhole.index
  have hpos : 0 < n := by
    by_contra! h
    have he : n = 0 := by omega
    simp [he] at hn
    omega
  let base := (data A f v s contact).base
  let N := A.scale.restartLength
  have hMono : StrictMono (boundaryAt A f s) := boundaryAt_increasing B hN
  have hFirst := hMono.monotone (show 1 ≤ n from hpos)
  rw [hn, boundaryAt_succ, boundaryAt_zero] at hFirst
  have hWidth := B.width_pos A
  have hFirstLen := (A.length_bounds B f s).1
  have hBase := (sender_base_range B H).2
  have hNorm := (B.normalization v s).2
  have hFirstPE : A.normalize v s + A.scale.stop ≤ e := by unfold Scale.stop; omega
  have hBasePE : base + A.scale.stop ≤ e := by dsimp [base, Scale.stop]; omega
  have hFirstRestart := first_restart_of_horizons H
    (fun i hi hi' => hPure i hi (hi'.trans_le hFirstPE))
    (fun i hi hi' => hPure i hi (hi'.trans_le hBasePE))
  have hCurve : ∀ j : ℕ, j + 1 ≤ n →
      boundaryAt A f s (j + 1) = base + ((j + 1 : ℕ) : ℤ) * N := by
    intro j
    induction j with
    | zero => simpa [base, N] using fun _ => hFirstRestart.2
    | succ j ih =>
      intro hj
      have he := ih (by omega)
      have hz := hMono (show j + 1 < n by omega)
      rw [hn, he] at hz
      let t := base + ((j + 1 : ℕ) : ℤ) * N
      have hNext := hMono.monotone hj
      rw [hn, boundaryAt_succ, he] at hNext
      change (A.evaluate f t).ending ≤ e at hNext
      have hLen := (A.length_bounds B f t).1
      have hHorizon : t + A.scale.stop ≤ e := by unfold Scale.stop; omega
      have hS := hStd (j + 1) (by omega) hz hHorizon
      have hComp : A.center s ≤ A.center t := by
        have hh := hMono.monotone (Nat.zero_le (j + 1))
        rw [boundaryAt_zero, he] at hh
        unfold Parameters.center
        omega
      have hR := hS.full_restart (fun k hk hk' => hPure k (hComp.trans hk) (hk'.trans_le hHorizon))
      rw [boundaryAt_succ, he, hR.2.2]
      push_cast
      ring
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  exact ⟨j + 1, hpos, hn.symm.trans (hCurve j le_rfl)⟩

theorem grid_at_wordEnd_horizon (B : A.Bounds) (H : Sender A f v legal Δ I s offset contact middle)
    (hN : 11 * A.scale.width < A.scale.restartLength) {e : ℤ}
    (hWhole : Boundaries A f s e) (hWord : s < e)
    (hPure : AgreesOn f v (A.center s) e)
    (hStd : ∀ j : ℕ, 0 < j →
      (data A f v s contact).base + (j : ℤ) * A.scale.restartLength + A.scale.stop ≤ e →
      StandardHead A f v ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength)) :
    ∃ n : ℕ, 0 < n ∧ e = (data A f v s contact).base + (n : ℤ) * A.scale.restartLength :=
  grid_at_wordEnd_bounded B H hN hWhole hWord hPure (fun j hj _ h => hStd j hj h)

theorem grid_at_wordEnd (B : A.Bounds) (H : Sender A f v legal Δ I s offset contact middle)
    (hN : 11 * A.scale.width < A.scale.restartLength) {e : ℤ}
    (hWhole : Boundaries A f s e) (hWord : s < e)
    (hPure : AgreesOn f v (A.center s) e)
    (hStd : ∀ j : ℕ, 0 < j →
      (data A f v s contact).base + (j : ℤ) * A.scale.restartLength < e →
      StandardHead A f v ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength)) :
    ∃ n : ℕ, 0 < n ∧ e = (data A f v s contact).base + (n : ℤ) * A.scale.restartLength :=
  grid_at_wordEnd_bounded B H hN hWhole hWord hPure (fun j hj h _ => hStd j hj h)

theorem word_end_stopping_coverage (B : A.Bounds)
    (H : Sender A f v legal Δ I s offset contact middle)
    (hN : 11 * A.scale.width < A.scale.restartLength) {e G : ℤ}
    (hWhole : Boundaries A f s e) (hWord : s < e)
    (hPure : AgreesOn f v (A.center s) e)
    (hStd : ∀ j : ℕ, 0 < j →
      (data A f v s contact).base + (j : ℤ) * A.scale.restartLength + A.scale.stop ≤ e →
      StandardHead A f v ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength))
    (P : Fields) (next : ℤ → Prop) (hG : 0 < G) (hOffset : 0 ≤ offset)
    (hSum : offset + G < A.scale.restartLength) :
    ∃ j : ℕ, let base := (data A f v s contact).base + (j : ℤ) * A.scale.restartLength
      G ≤ e - (base + offset) ∧ Stops A f P base G e next none .noDisagreement e := by
  obtain ⟨n, hn, hEnd⟩ := grid_at_wordEnd_horizon B H hN hWhole hWord hPure hStd
  let base := (data A f v s contact).base
  let N := A.scale.restartLength
  have hπ := B.width_pos A
  have hNp : 0 < N := by dsimp [N]; omega
  have hNle : N ≤ (n : ℤ) * N := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ n by omega) hNp.le
  have hFit : G ≤ e - (base + offset) := by change e = base + (n : ℤ) * N at hEnd; omega
  have hDvd : N ∣ e - base := by
    refine ⟨(n : ℤ), ?_⟩
    change e = base + (n : ℤ) * N at hEnd
    rw [mul_comm]
    omega
  obtain ⟨j, hj, hej, _⟩ := maximal_padding_wordEnd hNp hOffset hG hSum hFit hDvd
  refine ⟨j, ?_, .endOfWord hej⟩
  change G ≤ e - (base + (j : ℤ) * N + offset)
  omega

end StarHeight.DeepTracking
