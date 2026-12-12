module

public import StarHeight.DeepStop

@[expose] public section

namespace StarHeight.DeepTracking

open EpisodeTerminal.Parameters
open OAI.GeneralizedStarHeight LocalMarkers EpisodeTerminal EpisodeEndpoint DeepStop

variable {α V : Type*} [AddCommGroup V]
variable {A : Parameters α V} {f v : ℤ → α} {s q : ℤ}

/-- Successive boundaries in the actual parsing of the skipped words. -/
inductive Boundaries (A : Parameters α V) (f : ℤ → α) (s : ℤ) : ℤ → Prop where
  | start : Boundaries A f s s
  | step {t : ℤ} (prev : Boundaries A f s t)
      (skip : SkippedAt A f t) (positive : t < (A.evaluate f t).ending) :
      Boundaries A f s (A.evaluate f t).ending

theorem Boundaries.advance {t e : ℤ} (H : Boundaries A f s t)
    (hSkip : SkippedAt A f t) (hE : (A.evaluate f t).ending = e) (hPos : t < e) :
    Boundaries A f s e := hE ▸ .step H hSkip (hE.symm ▸ hPos)

theorem Boundaries.append {t e : ℤ} (H : Boundaries A f s t) (H' : Boundaries A f t e) :
    Boundaries A f s e := by
  induction H' with
  | start => exact H
  | step _ hs hp ih => exact .step ih hs hp

theorem upper_lt (H : A.Bounds) (r : ℤ) :
    A.scale.upper (r % A.scale.modulus) < A.scale.restartLength - 19 * A.scale.width := by
  have hp := A.searches.B_pos
  have hm : 0 < A.scale.modulus := A.same_modulus ▸ hp
  have hres := Int.emod_lt_of_pos r hm
  have hMul := mul_lt_mul_of_pos_right hres H.stride_pos
  rw [← H.width] at hMul
  unfold Scale.upper
  omega

theorem restart_disagreement_lower {legal Δ I P contact middle}
    (H : DeepHead.Sender A f v legal Δ I s P contact middle) (HB : A.Bounds)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q)
    (hRestart : (A.evaluate f s).regular = false) :
    A.scale.restartLength - 20 * A.scale.width ≤ q - A.normalize v s := by
  by_contra! hShort
  have hπ := HB.width_pos
  have hq' : q < A.normalize v s + A.scale.stop := by unfold Scale.stop; omega
  have hres : (0 : ℤ) ≤ (q - A.normalize v s) % A.scale.modulus := by
    have hp := A.searches.B_pos
    have hm : 0 < A.scale.modulus := A.same_modulus ▸ hp
    exact Int.emod_nonneg _ hm.ne'
  have hMul := mul_nonneg hres HB.stride_pos.le
  have hT : q - A.normalize v s < A.scale.upper ((q - A.normalize v s) % A.scale.modulus) := by
    unfold Scale.upper
    omega
  have hSome : ∃ e, A.scale.unmarkedEnd (A.normalize v s) q = some e := by
    by_cases h : q - A.normalize v s < A.scale.lower ((q - A.normalize v s) % A.scale.modulus)
    · exact ⟨A.normalize v s + A.scale.restartLength - 2 * A.scale.width +
        A.scale.roundState (q - A.normalize v s), by simp [Scale.unmarkedEnd, h]⟩
    · exact ⟨q + 15 * A.scale.width, by simp [Scale.unmarkedEnd, h, hT]⟩
  obtain ⟨e, he⟩ := hSome
  have hNext : A.nextMismatch f v (A.center s) (A.normalize v s) = some q := by
    unfold Parameters.nextMismatch
    rw [DeepCross.first_mismatch_from_disagreement hq]
    exact ite_eq_left hq'
  simp [Parameters.evaluate, H.no_marker, H.seed, Parameters.unmarked, hNext, he] at hRestart

theorem restart_long_after_cut {legal Δ I P contact middle}
    (H : DeepHead.Sender A f v legal Δ I s P contact middle) (HB : A.Bounds)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q)
    (hRestart : (A.evaluate f s).regular = false)
    (hBase : (DeepHead.data A f v s contact).base - A.normalize v s ≤ A.scale.width)
    (hP : 100 * P < 30 * A.scale.restartLength)
    (hMargin : 2100 * A.scale.width ≤ 4 * A.scale.restartLength) :
    66 * A.scale.restartLength < 100 * (q - ((DeepHead.data A f v s contact).base + P)) := by
  have hLower := restart_disagreement_lower H HB hq hRestart
  omega

theorem first_full_restart {legal Δ I P contact middle}
    (H : DeepHead.Sender A f v legal Δ I s P contact middle)
    (hPure : AgreesOn f v (A.center s) ((DeepHead.data A f v s contact).base + A.scale.restartLength))
    (hStop : A.normalize v s + A.scale.stop ≤
      (DeepHead.data A f v s contact).base + A.scale.restartLength)
    (hStop' : A.scale.stop ≤ A.scale.restartLength) :
    (A.evaluate f s).regular = false ∧
      (A.evaluate f s).ending = (DeepHead.data A f v s contact).base + A.scale.restartLength := by
  let base := (DeepHead.data A f v s contact).base
  have hNorm : A.nextMismatch f v (A.center s) (A.normalize v s) = none :=
    mismatch_none_of_agrees fun i hi hi' => hPure i hi (hi'.trans_le hStop)
  have hBase : A.nextMismatch f v (A.center s) base = none :=
    mismatch_none_of_agrees fun i hi hi' => hPure i hi (by omega)
  have hRestart : A.evaluate f s = A.restart f s v (A.normalize v s) := by
    simp [Parameters.evaluate, H.no_marker, H.seed, Parameters.unmarked, hNorm]
  rw [hRestart]
  have he : (A.restart f s v (A.normalize v s)).base = base := same_restart_base H
  refine ⟨rfl, ?_⟩
  change A.scale.restartEnd (A.restart f s v (A.normalize v s)).base
    (A.nextMismatch f v (A.center s) (A.restart f s v (A.normalize v s)).base) =
      base + A.scale.restartLength
  rw [he, hBase]
  rfl

/-- After matching padding blocks, each completed standard episode advances
the true parsing by one restart length. -/
theorem track_standard (hN : 0 < A.scale.restartLength) {base : ℤ}
    (first : Boundaries A f s (base + A.scale.restartLength)) (n : ℕ)
    (hHead : ∀ j : ℕ, j < n → StandardHead A f v
      (base + (j + 1 : ℕ) * A.scale.restartLength))
    (hPure : ∀ j : ℕ, j < n → AgreesOn f v
      (A.center (base + (j + 1 : ℕ) * A.scale.restartLength))
      (base + (j + 1 : ℕ) * A.scale.restartLength + A.scale.stop)) :
    Boundaries A f s (base + (n + 1 : ℕ) * A.scale.restartLength) := by
  induction n with
  | zero => simpa using first
  | succ n ih =>
    have hprev := ih (fun j hj => hHead j (by omega)) (fun j hj => hPure j (by omega))
    have ⟨hrest, _, hend⟩ := (hHead n (by omega)).full_restart (hPure n (by omega))
    have hEq : base + ((n + 1 : ℕ) : ℤ) * A.scale.restartLength + A.scale.restartLength =
        base + ((n + 1 + 1 : ℕ) : ℤ) * A.scale.restartLength := by push_cast; ring
    have hpos : base + ((n + 1 : ℕ) : ℤ) * A.scale.restartLength <
        base + ((n + 1 + 1 : ℕ) : ℤ) * A.scale.restartLength := by omega
    exact hprev.advance (.inl hrest) (hend.trans hEq) hpos

/-- If the tail test fails below one block, moving one block back places
the disagreement within the next episode's minimum possible length. -/
theorem failed_tail_short (H : A.Bounds) (P : Fields) {r : ℤ}
    (hShift : -A.scale.width ≤ P.normalizedShift)
    (hf : ¬ TailTest A.scale P r) :
    r < A.scale.restartLength - 11 * A.scale.width := by
  have hπ := H.width_pos
  cases hr : P.row
  · have hT := upper_lt H (r + P.normalizedShift)
    simp only [TailTest, hr, not_le] at hf
    omega
  · have hT := upper_lt H (r + P.normalizedShift)
    simp only [TailTest, hr, not_le] at hf
    omega
  · simp only [TailTest, hr, not_le] at hf
    omega

end StarHeight.DeepTracking
