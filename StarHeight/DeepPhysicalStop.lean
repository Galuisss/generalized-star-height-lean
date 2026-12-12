module

public import StarHeight.DeepPhysical

@[expose] public section

namespace StarHeight.DeepPhysical

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint
open DeepHead DeepStop DeepTracking DeepActual DeepCoverage

variable {α V : Type*} [AddCommGroup V]
variable {A : Parameters α V} {f v : ℤ → α} {origin s q e : ℤ}
variable {offset I : ℤ} {Δ : Set ℤ} {legal : (ℤ → α) → ℤ → Prop}
variable {contact : Option ℤ} {middle : Bool}

theorem reaches_grid_before_mismatch (B : A.Bounds)
    (S : Sender A f v legal Δ I s offset contact middle)
    (hN : 11 * A.scale.width < A.scale.restartLength) {G : ℤ} (hG : G ≤ A.scale.restartLength)
    (hStart : Boundaries A f origin s)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q)
    (hStd : ∀ j : ℕ, 0 < j →
      (data A f v s contact).base + (j : ℤ) * A.scale.restartLength + G ≤ q →
      StandardHead A f v ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength))
    (j : ℕ) (hj : 0 < j)
    (hBefore : (data A f v s contact).base + (j : ℤ) * A.scale.restartLength ≤ q) :
    Boundaries A f origin ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength) := by
  apply grid_reaches B S hN hStart j hj
  · exact fun i hi hi' => DeepCross.agrees_before_first hq i hi (hi'.trans_le hBefore)
  · intro k hk hkj
    apply hStd k hk
    have hπ := B.width_pos A
    have hNp : 0 ≤ A.scale.restartLength := by omega
    have hK : ((k + 1 : ℕ) : ℤ) ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hkj)
    have hMul := mul_le_mul_of_nonneg_right hK hNp
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hMul
    omega

/-- A decoded stopping witness returns to the actual skipped parsing. This
uses one real episode for a tail and two only in the absorbing case. -/
theorem disagreement_stop_on_boundary (B : A.Bounds)
    (S : Sender A f v legal Δ I s offset contact middle)
    (hN : 11 * A.scale.width < A.scale.restartLength) {G available : ℤ}
    (hG : 0 ≤ G) (hGmax : G ≤ A.scale.restartLength) (hP : 0 ≤ offset)
    (hWhole : Boundaries A f origin e) (hStart : Boundaries A f origin s) (hs : s < e)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q) (hqEnd : q < e)
    (hCenter : A.center s - s ≤ G)
    (hStd : ∀ j : ℕ, 0 < j →
      (data A f v s contact).base + (j : ℤ) * A.scale.restartLength + G ≤ q →
      StandardHead A f v ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength))
    (P : Fields) (_hRow : P.row = (data A f v s contact).row) (hMid : P.middle = middle)
    (hShift : P.row ≠ .marked → P.normalizedShift = (data A f v s contact).base - A.normalize v s)
    (hShiftBound : P.normalizedShift ≤ A.scale.width)
    (hMarked : P.row = .marked → A.normalize v s - 4 * A.scale.width ≤ (data A f v s contact).base)
    (j : ℕ)
    (hRoom : (data A f v s contact).base + (j : ℤ) * A.scale.restartLength + offset + G ≤ q)
    {next : ℤ → Prop} {kind : Kind} {b : ℤ}
    (hStop : Stops A f P ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength)
      G available next (some q) kind b) :
    Boundaries A f origin b := by
  let base := (data A f v s contact).base
  let N := A.scale.restartLength
  let t := base + (j : ℤ) * N
  change t + offset + G ≤ q at hRoom
  change Stops A f P t G available next (some q) kind b at hStop
  by_cases hKind : kind = .absorb ∨ kind = .nextSender
  · have ht : t + N ≤ q := by
      cases hStop with
      | tail => simp at hKind
      | middle => simp at hKind
      | absorb h _ _ _ _ => dsimp only [N]; omega
      | nextSender h _ _ _ => dsimp only [N]; omega
    have hEq : t + N = base + ((j + 1 : ℕ) : ℤ) * N := by
      dsimp [t]
      ring
    have hPivot : Boundaries A f origin (t + A.scale.restartLength) := by
      change Boundaries A f origin (t + N)
      rw [hEq]
      exact reaches_grid_before_mismatch B S hN hGmax hStart hq hStd _ (Nat.succ_pos _)
        (hEq ▸ ht)
    exact second_stop_boundary B hN hPivot hStop hKind
  by_cases hj : j = 0
  · have ht : t = base := by simp [t, hj]
    rw [ht] at hStop
    have hsSkip : SkippedAt A f s := hWhole.next_skipped B hN hStart hs
    cases hStop with
    | tail hRange hTest =>
      apply result_endpoint_boundary B hN hStart hsSkip
      cases h : P.row with
      | marked =>
        exact marked_initial_tail S B (by simpa only [TailTest, h, base] using hTest)
          (hMarked h) hq
      | plain | unmarked =>
        have hGood : P.row ≠ .marked := by rw [h]; decide
        have hShift' := hShift hGood
        have hEq : q - base + P.normalizedShift = q - A.normalize v s := by dsimp [base]; omega
        simp only [TailTest, h, hEq] at hTest
        exact (initial_restart_tail S (B.width_pos A) hq hTest).2
    | middle hM _ hBefore hEnd =>
      apply result_endpoint_boundary B hN hStart hsSkip
      have hu := upper_lt B (q - base)
      have hπ := B.width_pos A
      have hBefore' : q < base + A.scale.stop := by unfold Scale.stop; omega
      exact initial_middle_end S (hMid ▸ hM) hq hBefore' hEnd
    | absorb => simp at hKind
    | nextSender => simp at hKind
  · have hj' : 0 < j := Nat.pos_of_ne_zero hj
    have hReach : Boundaries A f origin t :=
      reaches_grid_before_mismatch B S hN hGmax hStart hq hStd j hj' (by change t ≤ q; omega)
    have hsK : SkippedAt A f t := hWhole.next_skipped B hN hReach (by omega)
    have hStd' : StandardHead A f v t := hStd j hj' (by change t + G ≤ q; omega)
    have ho : s ≤ t := by
      have hb := (sender_base_range B S).1
      have hp := B.width_pos A
      have hr : N ≤ (j : ℤ) * N := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ j by omega) (by omega)
      dsimp [t, base, N] at *
      omega
    have hc : A.center s ≤ A.center t := by unfold Parameters.center; omega
    have hc' : A.center t ≤ q := by unfold Parameters.center at *; omega
    have hq' : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center t) q :=
      ⟨hq.1, hc', fun i hi hi' => hq.2.2 i hi (hc.trans hi')⟩
    cases hStop with
    | tail hRange hTest =>
      exact result_endpoint_boundary B hN hReach hsK
        (tail_at_standard B hStd' hShiftBound hTest hq')
    | middle hM _ hBefore hEnd =>
      exact result_endpoint_boundary B hN hReach hsK (middle_at_standard hStd' B hq' hBefore hEnd)
    | absorb => simp at hKind
    | nextSender => simp at hKind

end StarHeight.DeepPhysical
