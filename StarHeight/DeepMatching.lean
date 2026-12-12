module

public import StarHeight.DeepFromDeep
public import StarHeight.DeepGridTrajectory

@[expose] public section

namespace StarHeight.DeepMatching

open OAI.GeneralizedStarHeight LocalMarkers WordIntervals
open EpisodeTerminal EpisodeTerminal.Parameters DeepCross DeepHead DeepStop DeepTracking DeepPhysical
open scoped Computability

variable {α V : Type*} [AddCommGroup V] {A : Parameters α V}
variable {f v : ℤ → α} {origin s k l e : ℤ}
variable {I offset G : ℤ} {Δ : Set ℤ} {contact : Option ℤ} {mid : Bool}
variable {legal : (ℤ → α) → ℤ → Prop}


/-- A legal candidate at a deep join has the true phase. On the restart grid
the comparison uses the actual standard head at the candidate cut. -/
theorem phase_at_cut (B : A.Bounds)
    (S : Sender A f v legal Δ I s offset contact mid)
    (hLong : 11 * A.scale.width < A.scale.restartLength)
    (hStart : Boundaries A f origin s) (hWhole : Boundaries A f origin e) (hs : s < e)
    (hCut : k = (data A f v s contact).base + offset)
    (hCenterCut : A.center s ≤ k) (hCenterRoom : A.center s - s ≤ offset)
    (hG : 0 ≤ G) (hOffset : G ≤ offset)
    (hStd : ∀ j : ℕ, 0 < j →
      AgreesOn f v (A.center s) ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength + G) →
      StandardHead A f v ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength))
    (hInit : ∀ q u, MarkerSearch.FirstAfter {x | f x ≠ v x} (A.center s) q →
      SkippedAt A f s → ShortPeriod A.searches.d u → legal u k →
      AgreesOn f u k (k + 2 * (A.adjustLength : ℤ)) → u = v)
    (hLater : ∀ (j : ℕ) q u, 0 < j →
      let t := (data A f v s contact).base + (j : ℤ) * A.scale.restartLength
      MarkerSearch.FirstAfter {x | f x ≠ v x} (A.center t) q →
      SkippedAt A f t → StandardHead A f v t →
      ShortPeriod A.searches.d u → legal u (t + offset) →
      AgreesOn f v (A.center t) (t + offset) →
      AgreesOn f u (t + offset) (t + offset + 2 * (A.adjustLength : ℤ)) → u = v)
    (j : ℕ) {u : ℤ → α} (hu : ShortPeriod A.searches.d u)
    (hPrefix : AgreesOn f v (A.center s) (k + (j : ℤ) * A.scale.restartLength))
    (hLegal : legal u (k + (j : ℤ) * A.scale.restartLength))
    (huAg : AgreesOn f u (k + (j : ℤ) * A.scale.restartLength)
      (k + (j : ℤ) * A.scale.restartLength + 2 * (A.adjustLength : ℤ)))
    (hFar : k + (j : ℤ) * A.scale.restartLength + 2 * (A.adjustLength : ℤ) ≤ e) : u = v := by
  let N := A.scale.restartLength
  let cut := k + (j : ℤ) * N
  let base := (data A f v s contact).base
  have hπ := B.width_pos A
  have hN : 0 < N := by dsimp only [N]; omega
  have hA : 0 < A.adjustLength :=
    (pow_pos (by have := A.searches.d_ge; omega : 0 < A.searches.d) 2).trans_le A.adjustMin
  have hG' : 0 ≤ offset := hG.trans hOffset
  change cut + 2 * (A.adjustLength : ℤ) ≤ e at hFar
  have hFar' : cut < e := by omega
  have hv := (A.seed_spec.mp S.seed).1
  by_cases hNone : mismatch f v (A.center s) e = none
  · have hAg := first_mismatch_before hNone
    have hCenter : A.center s ≤ cut := by
      have he := mul_nonneg (show (0 : ℤ) ≤ j by positivity) hN.le
      dsimp only [cut]
      omega
    apply short_agreement (r := A.adjustLength) hu hv A.adjustMin
    intro x hx hx'
    change cut ≤ x at hx
    change x < cut + A.adjustLength at hx'
    exact (huAg x hx (by change x < cut + _; omega)).symm.trans
      (hAg x (hCenter.trans hx) (by omega))
  · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists.mp hNone
    have hFound := mismatch_found hq.symm
    by_cases hj₀ : j = 0
    · subst j
      simp only [Nat.cast_zero, zero_mul, add_zero] at huAg hLegal
      exact hInit q u hFound.1 (hWhole.next_skipped B hLong hStart hs) hu hLegal huAg
    · let t := base + (j : ℤ) * N
      have htEq : cut = t + offset := by dsimp only [cut,t,base,N]; rw [hCut]; ring
      have hCompare (i : ℕ) (hi : i ≤ j) :
          (data A f v s contact).base + (i : ℤ) * A.scale.restartLength + G ≤ cut := by
        have he := mul_le_mul_of_nonneg_right (show (i : ℤ) ≤ j by omega) hN.le
        change base + (i : ℤ) * N + G ≤ cut
        rw [htEq]
        dsimp only [t]
        omega
      have ht : Boundaries A f origin t :=
        grid_reaches B S hLong hStart j (Nat.pos_of_ne_zero hj₀)
          (fun x hx hx' => hPrefix x hx (by change x < t at hx'; change x < cut; omega))
          (fun i hi hij => hStd i hi (fun x hx hx' => hPrefix x hx (hx'.trans_le (hCompare i hij.le))))
      have hStd' := hStd j (Nat.pos_of_ne_zero hj₀)
        (fun x hx hx' => hPrefix x hx (hx'.trans_le (hCompare j le_rfl)))
      have hSle : s ≤ t := by
        have hb := (sender_base_range B S).1
        have hMul : N ≤ (j : ℤ) * N := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ j by omega) hN.le
        change s - 5 * A.scale.width ≤ base at hb
        dsimp only [N,t] at *
        omega
      have hCenter : A.center s ≤ A.center t := by unfold Parameters.center; omega
      have hQ : MarkerSearch.FirstAfter {x | f x ≠ v x} (A.center t) q := by
        refine ⟨hFound.1.1, ?_, fun x hx hx' => hFound.1.2.2 x hx (hCenter.trans hx')⟩
        have hc : A.center t ≤ cut := by
          unfold Parameters.center at *
          omega
        by_contra! h
        exact hFound.1.1 (hPrefix q hFound.1.2.1 (by change q < cut; omega))
      have hTlt : t < e := by omega
      have hSkip := hWhole.next_skipped B hLong ht hTlt
      apply hLater j q u (Nat.pos_of_ne_zero hj₀) hQ hSkip hStd' hu
      · rwa [← htEq]
      · exact fun x hx hx' => hPrefix x (hCenter.trans hx) (by change x < cut; rw [htEq]; exact hx')
      · rwa [← htEq]

/-- Each block of an accepted padding word follows the sending continuation. -/
theorem matching_padding (B : A.Bounds)
    (S : Sender A f v legal Δ I s offset contact mid)
    (hLong : 11 * A.scale.width < A.scale.restartLength)
    (hStart : Boundaries A f origin s) (hWhole : Boundaries A f origin e)
    (hs : s < e) (hkl : k ≤ l) (hle : l ≤ e)
    (hCut : k = (data A f v s contact).base + offset)
    (hCenterCut : A.center s ≤ k) (hCenterRoom : A.center s - s ≤ offset)
    (hG : 0 ≤ G) (hOffset : G ≤ offset)
    {N : ℕ} (hN : A.scale.restartLength = N)
    (hFit : 2 * (A.adjustLength : ℤ) ≤ N)
    (hCov : ∀ (u : ℤ → α) t, legal u t ↔ legal (fun i => u (i + t)) 0)
    (hPad : piece f k l ∈ (DeepPads.padding A.searches.d N legal)∗)
    (hStd : ∀ j : ℕ, 0 < j →
      AgreesOn f v (A.center s) ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength + G) →
      StandardHead A f v ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength))
    (hInit : ∀ q u, MarkerSearch.FirstAfter {x | f x ≠ v x} (A.center s) q →
      SkippedAt A f s → ShortPeriod A.searches.d u → legal u k →
      AgreesOn f u k (k + 2 * (A.adjustLength : ℤ)) → u = v)
    (hLater : ∀ (j : ℕ) q u, 0 < j →
      let t := (data A f v s contact).base + (j : ℤ) * A.scale.restartLength
      MarkerSearch.FirstAfter {x | f x ≠ v x} (A.center t) q →
      SkippedAt A f t → StandardHead A f v t →
      ShortPeriod A.searches.d u → legal u (t + offset) →
      AgreesOn f v (A.center t) (t + offset) →
      AgreesOn f u (t + offset) (t + offset + 2 * (A.adjustLength : ℤ)) → u = v) :
    ∃ j : ℕ, l = k + (j : ℤ) * A.scale.restartLength ∧ AgreesOn f v (A.center s) l := by
  obtain ⟨n, hn, _⟩ := DeepPads.atBlocks_of_star hkl hPad
  have hπ := B.width_pos A
  have hNp : 0 < (N : ℤ) := by omega
  have hPure : AgreesOn f v (A.center s) k := by rw [hCut]; exact S.continuation
  suffices hMatch : ∀ j : ℕ, k + (j : ℤ) * N < l →
      NextMatches A f v (A.center s) (k + (j : ℤ) * N) legal by
    obtain ⟨m, hm, hAg⟩ := padding_sound (s := s) hCov hFit hkl hPure hPad hMatch
    exact ⟨m, by simpa only [hN] using hm, hAg⟩
  intro j hj hPrefix u hu hLegal huAg
  have hJ : j < n := by
    by_contra! h
    have hle' := mul_le_mul_of_nonneg_right (show (n : ℤ) ≤ j by omega) hNp.le
    omega
  have hFar : k + (j : ℤ) * N + (2 * (A.adjustLength : ℤ)) ≤ e := by
    have hle' := mul_le_mul_of_nonneg_right (show (j : ℤ) + 1 ≤ n by omega) hNp.le
    rw [add_mul, one_mul] at hle'
    omega
  apply phase_at_cut B S hLong hStart hWhole hs hCut hCenterCut hCenterRoom hG hOffset
    hStd hInit hLater j hu
  · rwa [hN]
  · rwa [hN]
  · rwa [hN]
  · rwa [hN]

end StarHeight.DeepMatching
