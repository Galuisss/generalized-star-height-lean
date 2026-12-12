module

public import StarHeight.DeepTracking

@[expose] public section

namespace StarHeight.DeepCoverage

open OAI.GeneralizedStarHeight LocalMarkers EpisodeTerminal EpisodeTerminal.Parameters
open EpisodeEndpoint DeepStop DeepTracking

variable {α V : Type*} [AddCommGroup V]
variable {A : Parameters α V} {f : ℤ → α} {vbase q : ℤ}

/-- Once the disagreement is known to lie inside the next episode, that
episode is absorbed except where the short-overrun continuation is used. -/
theorem long_or_short_stop (H : A.Bounds) (P : Fields) {base G e q : ℤ}
    {next : ℤ → Prop}
    (hπ : 0 < A.scale.width) (hN : A.scale.restartLength ≤ q - base)
    (hOff : q - (base + A.scale.restartLength) < A.scale.restartLength - 11 * A.scale.width)
    (hSkipped : SkippedAt A f (base + A.scale.restartLength))
    (hNext : q - (base + A.scale.restartLength) ≤ G →
      ¬ ShortAbsorb A f (base + A.scale.restartLength) → next (base + A.scale.restartLength)) :
    ∃ kind b, Stops A f P base G e next (some q) kind b := by
  have hHi : q - base < 2 * A.scale.restartLength + 4 * A.scale.width := by omega
  have hE := (A.length_bounds H f (base + A.scale.restartLength)).1
  have hInside : q < (A.evaluate f (base + A.scale.restartLength)).ending := by omega
  by_cases hShort : q - (base + A.scale.restartLength) ≤ G
  · by_cases hAbsorb : ShortAbsorb A f (base + A.scale.restartLength)
    · exact ⟨_, _, .absorb hN hHi hInside hSkipped (fun _ => hAbsorb)⟩
    · exact ⟨_, _, .nextSender hN hHi hShort (hNext hShort hAbsorb)⟩
  · exact ⟨_, _, .absorb hN hHi hInside hSkipped (fun hn => False.elim (hShort hn))⟩

/-- If the first test fails at the noninitial restart, moving back by
one block gives a feasible second stopping case. -/
theorem move_one_block_back (H : A.Bounds) (P : Fields)
    {j : ℕ} {G offset e : ℤ} {next : ℤ → Prop}
    (hPos : 0 < A.scale.restartLength) (hj : 0 < j)
    (hRoom : G ≤ q - (vbase + offset + (j : ℤ) * A.scale.restartLength))
    (hDist : 0 ≤ q - (vbase + (j : ℤ) * A.scale.restartLength))
    (hShift : -A.scale.width ≤ P.normalizedShift)
    (hTail : ¬ TailTest A.scale P (q - (vbase + (j : ℤ) * A.scale.restartLength)))
    (hSkip : SkippedAt A f (vbase + (j : ℤ) * A.scale.restartLength))
    (hNext : q - (vbase + (j : ℤ) * A.scale.restartLength) ≤ G →
      ¬ ShortAbsorb A f (vbase + (j : ℤ) * A.scale.restartLength) →
      next (vbase + (j : ℤ) * A.scale.restartLength)) :
    G ≤ q - (vbase + offset + ((j - 1 : ℕ) : ℤ) * A.scale.restartLength) ∧
      ∃ kind b, Stops A f P (vbase + ((j - 1 : ℕ) : ℤ) * A.scale.restartLength)
        G e next (some q) kind b := by
  have hEq : vbase + ((j - 1 : ℕ) : ℤ) * A.scale.restartLength + A.scale.restartLength =
      vbase + (j : ℤ) * A.scale.restartLength := by
    rw [Nat.cast_sub (by omega : 1 ≤ j)]
    push_cast
    ring
  have hπ := H.width_pos
  have hShort := failed_tail_short H P hShift hTail
  refine ⟨by omega, long_or_short_stop H P hπ (by omega) ?_ ?_ ?_⟩
  · rwa [hEq]
  · rwa [hEq]
  · rwa [hEq]

/-- The maximal padding count works unless it leaves a noninitial failing
tail test. In that case one fewer padding block suffices. -/
theorem stopping_coverage (H : A.Bounds) (P : Fields) {G offset e : ℤ}
    {next : ℤ → Prop}
    (hN : 0 < A.scale.restartLength) (hP : 0 ≤ offset) (hG : 0 < G)
    (hSum : offset + G < A.scale.restartLength - 11 * A.scale.width)
    (hFit : G ≤ q - (vbase + offset)) (hShift : -A.scale.width ≤ P.normalizedShift)
    (hSkip : ∀ j : ℕ, A.scale.restartLength ≤ q - (vbase + (j : ℤ) * A.scale.restartLength) →
      SkippedAt A f (vbase + (j : ℤ) * A.scale.restartLength + A.scale.restartLength))
    (hNext : ∀ j : ℕ, vbase + (j : ℤ) * A.scale.restartLength + A.scale.restartLength ≤ q →
      q - (vbase + (j : ℤ) * A.scale.restartLength + A.scale.restartLength) ≤ G →
      ¬ ShortAbsorb A f (vbase + (j : ℤ) * A.scale.restartLength + A.scale.restartLength) →
        next (vbase + (j : ℤ) * A.scale.restartLength + A.scale.restartLength))
    (hMiddle : q - vbase < A.scale.restartLength → ¬ TailTest A.scale P (q - vbase) →
      P.middle = true ∧ 65 * A.scale.restartLength ≤ 100 * (q - vbase) ∧
        q - vbase < A.scale.upper ((q - vbase) % A.scale.modulus) ∧
        ∃ b, A.scale.unmarkedEnd vbase q = some b) :
    ∃ j : ℕ, G ≤ q - (vbase + offset + (j : ℤ) * A.scale.restartLength) ∧
      ∃ kind b, Stops A f P (vbase + (j : ℤ) * A.scale.restartLength) G e next (some q) kind b := by
  have hπ := H.width_pos
  obtain ⟨j, hRoom, hGap, _⟩ := EpisodeDeep.maximal_block_count hN hFit
  let base := vbase + (j : ℤ) * A.scale.restartLength
  have hGap' : q - base < G + A.scale.restartLength + offset := by dsimp [base]; omega
  have hNonneg : 0 ≤ q - base := by dsimp [base]; omega
  by_cases hR : A.scale.restartLength ≤ q - base
  · exact ⟨j, hRoom, long_or_short_stop H P hπ hR (by omega) (hSkip j hR) (hNext j (by omega))⟩
  by_cases hTail : TailTest A.scale P (q - base)
  · exact ⟨j, hRoom, _, _, .tail (lt_of_not_ge hR) hTail⟩
  by_cases hj : j = 0
  · subst j
    simp only [Nat.cast_zero, zero_mul, add_zero, base] at hRoom hR hTail
    obtain ⟨hM, hRange, hBefore, b, hb⟩ := hMiddle (lt_of_not_ge hR) hTail
    refine ⟨0, by simpa using hRoom, Kind.middle, b, ?_⟩
    simpa only [Nat.cast_zero, zero_mul, add_zero] using
      (Stops.middle (f := f) (G := G) (e := e) (nextSender := next) hM hRange hBefore hb)
  · let j' := j - 1
    have hBase : vbase + (j' : ℤ) * A.scale.restartLength + A.scale.restartLength = base := by
      dsimp [j', base]
      rw [Nat.cast_sub (by omega : 1 ≤ j)]
      push_cast
      ring
    have hR' : A.scale.restartLength ≤ q - (vbase + (j' : ℤ) * A.scale.restartLength) := by omega
    have hSkip' : SkippedAt A f base := by simpa only [hBase] using hSkip j' hR'
    have hNext' : q - base ≤ G → ¬ ShortAbsorb A f base → next base := by
      simpa only [hBase] using hNext j' (by omega)
    exact ⟨j', move_one_block_back H P hN (Nat.pos_of_ne_zero hj) hRoom hNonneg hShift hTail hSkip' hNext'⟩

/-- A concrete stopping witness in the second rule returns to a true
boundary, provided the standard restart through its pivot is complete. -/
theorem second_stop_boundary (H : A.Bounds) {s base G e : ℤ} {P : Fields} {next : ℤ → Prop}
    {kind : Kind} {b : ℤ}
    (_hN : 11 * A.scale.width < A.scale.restartLength)
    (hPivot : Boundaries A f s (base + A.scale.restartLength))
    (HStop : Stops A f P base G e next (some q) kind b)
    (hKind : kind = .absorb ∨ kind = .nextSender) :
    Boundaries A f s b := by
  cases HStop with
  | tail => simp at hKind
  | middle => simp at hKind
  | nextSender => exact hPivot
  | absorb _ _ _ hSkipped _ =>
    have hp := (A.length_bounds H f (base + A.scale.restartLength)).1
    exact .step hPivot hSkipped (by omega)

end StarHeight.DeepCoverage
