module

public import StarHeight.DeepPhysicalStop

@[expose] public section

namespace StarHeight.DeepGridTrajectory

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint
open DeepHead DeepStop DeepTracking

variable {α V : Type*} [AddCommGroup V]
variable {A : Parameters α V} {f v : ℤ → α} {origin s : ℤ}
variable {offset I : ℤ} {Δ : Set ℤ} {legal : (ℤ → α) → ℤ → Prop}
variable {contact : Option ℤ} {middle : Bool}

/-- The position of the nth canonical episode boundary in a section that
continues through whole restart lengths. -/
theorem boundaryAt_eq (B : A.Bounds)
    (S : Sender A f v legal Δ I s offset contact middle)
    (hN : 11 * A.scale.width < A.scale.restartLength)
    (n : ℕ)
    (hPure : AgreesOn f v (A.center s) ((data A f v s contact).base + (n : ℤ) * A.scale.restartLength))
    (hStd : ∀ j : ℕ, 0 < j → j < n →
      StandardHead A f v ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength)) :
    ∀ j : ℕ, 0 < j → j ≤ n →
      boundaryAt A f s j = (data A f v s contact).base + (j : ℤ) * A.scale.restartLength := by
  let base := (data A f v s contact).base
  let N := A.scale.restartLength
  have hπ := B.width_pos A
  have hPos : 0 < N := by dsimp only [N]; omega
  have hBase := (sender_base_range B S).1
  have hNorm := (B.normalization v s).2
  change s - 5 * A.scale.width ≤ base at hBase
  intro j hj hJn
  induction j with
  | zero => omega
  | succ j ih =>
    have hn : ((j + 1 : ℕ) : ℤ) * N ≤ (n : ℤ) * N :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hJn) hPos.le
    have hOne (h : 0 < n) : N ≤ (n : ℤ) * N := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show (1 : ℤ) ≤ n by omega) hPos.le
    cases j with
    | zero =>
      have hFull := hOne (by omega)
      have hR₁ : A.normalize v s + A.scale.stop ≤ base + (n : ℤ) * N := by
        unfold Scale.stop
        dsimp only [N] at *
        omega
      have hR₂ : base + A.scale.stop ≤ base + (n : ℤ) * N := by
        unfold Scale.stop
        dsimp only [N] at *
        omega
      have hEnd := (first_restart_of_horizons S
        (fun z hz hz' => hPure z hz (hz'.trans_le hR₁))
        (fun z hz hz' => hPure z hz (hz'.trans_le hR₂))).2
      simpa only [boundaryAt_succ, boundaryAt_zero, Nat.zero_add, Nat.cast_one, one_mul] using hEnd
    | succ j =>
      have he := ih (Nat.succ_pos _) (by omega)
      let t := base + ((j + 1 : ℕ) : ℤ) * N
      have hs' : s ≤ t := by
        have hJ : N ≤ ((j + 1 : ℕ) : ℤ) * N := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (show (1 : ℤ) ≤ (j + 1 : ℕ) by omega) hPos.le
        dsimp only [t, N] at *
        omega
      have hTerm : t + A.scale.stop ≤ base + (n : ℤ) * N := by
        have hh : ((j + 1 + 1 : ℕ) : ℤ) * N = ((j + 1 : ℕ) : ℤ) * N + N := by push_cast; ring
        change ((j + 1 + 1 : ℕ) : ℤ) * N ≤ (n : ℤ) * N at hn
        rw [hh] at hn
        unfold Scale.stop
        dsimp only [t, N] at *
        omega
      have ht := hStd (j + 1) (Nat.succ_pos _) (by omega)
      have hEnd := (ht.full_restart (fun z hz hz' => hPure z
        ((show A.center s ≤ A.center t by unfold Parameters.center; omega).trans hz)
        (hz'.trans_le hTerm))).2.2
      rw [boundaryAt_succ, he]
      change (A.evaluate f t).ending = base + ((j + 1 + 1 : ℕ) : ℤ) * N
      rw [hEnd]
      dsimp only [t, N]
      push_cast
      ring

/-- Every consumed episode before a restart grid boundary has the sender's
seed. The first and later episodes are distinguished by their true origins. -/
theorem phased_before_grid (B : A.Bounds)
    (S : Sender A f v legal Δ I s offset contact middle)
    (hN : 11 * A.scale.width < A.scale.restartLength)
    (n : ℕ) (hn : 0 < n)
    (hPure : AgreesOn f v (A.center s) ((data A f v s contact).base + (n : ℤ) * A.scale.restartLength))
    (hStd : ∀ j : ℕ, 0 < j → j < n →
      StandardHead A f v ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength))
    (hStart : Boundaries A f origin s) :
    ∀ z, Boundaries A f origin z → s ≤ z →
      z < (data A f v s contact).base + (n : ℤ) * A.scale.restartLength →
      A.seed f (A.center z) = some v ∧ (z = s ∨
        ∃ j : ℕ, 0 < j ∧ z = (data A f v s contact).base + (j : ℤ) * A.scale.restartLength ∧
          A.normalize v z = z) := by
  intro z hB hsz hzn
  have hB' := hB.drop_prefix B hN hStart hsz
  obtain ⟨j, hj, _⟩ := hB'.index
  have hGrid := boundaryAt_eq B S hN n hPure hStd
  rw [← hGrid n hn le_rfl, ← hj] at hzn
  have hjn := (boundaryAt_increasing B hN (f := f) (s := s)).lt_iff_lt.mp hzn
  cases j with
  | zero =>
    rw [boundaryAt_zero] at hj
    rw [← hj]
    exact ⟨S.seed, .inl rfl⟩
  | succ j =>
    have hEq := hj.symm.trans (hGrid _ (Nat.succ_pos _) hjn.le)
    have hSt := hStd _ (Nat.succ_pos _) hjn
    rw [hEq]
    exact ⟨hSt.seed, .inr ⟨j + 1, Nat.succ_pos _, rfl, hSt.normalized⟩⟩

/-- Every consumed episode before a restart grid boundary has the sender's
seed. The first and later episodes are distinguished by their true origins. -/
theorem consumed_before_grid (B : A.Bounds)
    (S : Sender A f v legal Δ I s offset contact middle)
    (hN : 11 * A.scale.width < A.scale.restartLength)
    (n : ℕ) (hn : 0 < n)
    (hPure : AgreesOn f v (A.center s) ((data A f v s contact).base + (n : ℤ) * A.scale.restartLength))
    (hStd : ∀ j : ℕ, 0 < j → j < n →
      StandardHead A f v ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength))
    (hStart : Boundaries A f origin s) :
    ∀ z, Boundaries A f origin z → s ≤ z →
      z < (data A f v s contact).base + (n : ℤ) * A.scale.restartLength →
      A.seed f (A.center z) = some v :=
  fun z hz hzs hzn => (phased_before_grid B S hN n hn hPure hStd hStart z hz hzs hzn).1

/-- At most one restart origin is consumed after a reached intermediate
start if the receiver stops at that start's actual successor. -/
theorem consumed_split {z t b : ℤ} (B : A.Bounds)
    (hN : 11 * A.scale.width < A.scale.restartLength)
    (ht : Boundaries A f origin t) (hz : Boundaries A f origin z)
    (hb : b = (A.evaluate f t).ending) (hzB : z < b) : z < t ∨ z = t := by
  by_contra! h
  have htz : t < z := lt_of_le_of_ne h.1 (Ne.symm h.2)
  obtain ⟨j, he, _⟩ := (hz.drop_prefix B hN ht htz.le).index
  have hj : 0 < j := by
    by_contra! hn
    have h0 : j = 0 := by omega
    rw [h0, boundaryAt_zero] at he
    omega
  have hle := (boundaryAt_increasing B hN (f := f) (s := t)).monotone (show 1 ≤ j by omega)
  rw [he, boundaryAt_succ, boundaryAt_zero, ← hb] at hle
  omega

end StarHeight.DeepGridTrajectory
