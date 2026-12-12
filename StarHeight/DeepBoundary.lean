module

public import StarHeight.DeepActual

@[expose] public section

namespace StarHeight.DeepTracking

open EpisodeTerminal EpisodeTerminal.Parameters DeepStop

variable {α V : Type*} [AddCommGroup V]
variable {A : Parameters α V} {f : ℤ → α} {s e t : ℤ}

/-- The ordered positions in the deterministic episode parsing. -/
noncomputable def boundaryAt (A : Parameters α V) (f : ℤ → α) (s : ℤ) : ℕ → ℤ
  | 0 => s
  | n + 1 => (A.evaluate f (boundaryAt A f s n)).ending

@[simp] theorem boundaryAt_zero (A : Parameters α V) (f : ℤ → α) (s : ℤ) :
    boundaryAt A f s 0 = s := rfl

@[simp] theorem boundaryAt_succ (A : Parameters α V) (f : ℤ → α) (s : ℤ) (n : ℕ) :
    boundaryAt A f s (n + 1) = (A.evaluate f (boundaryAt A f s n)).ending := rfl

theorem boundaryAt_increasing (H : A.Bounds) (hN : 11 * A.scale.width < A.scale.restartLength) :
    StrictMono (boundaryAt A f s) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := (A.length_bounds H f (boundaryAt A f s n)).1
  rw [boundaryAt_succ]
  omega

theorem Boundaries.index (H : Boundaries A f s t) :
    ∃ n : ℕ, boundaryAt A f s n = t ∧ ∀ j < n, SkippedAt A f (boundaryAt A f s j) := by
  induction H with
  | start => exact ⟨0, rfl, by omega⟩
  | @step t prev hs hp ih =>
    obtain ⟨n, hn, h⟩ := ih
    refine ⟨n + 1, by simp [hn], ?_⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
    · exact h _ hlt
    · simpa only [hn] using hs

theorem boundaries_of_index (H : A.Bounds) (hN : 11 * A.scale.width < A.scale.restartLength)
    (n : ℕ) (hS : ∀ j < n, SkippedAt A f (boundaryAt A f s j)) :
    Boundaries A f s (boundaryAt A f s n) := by
  induction n with
  | zero => exact .start
  | succ n ih =>
    have hI : StrictMono (boundaryAt A f s) := boundaryAt_increasing H hN
    apply Boundaries.advance (ih fun j hj => hS j (by omega)) (hS n (by omega)) rfl
    exact hI (Nat.lt_succ_self _)

/-- An interior boundary in the deterministic skipped parsing inherits the
next episode's classification from the whole parsed word. -/
theorem Boundaries.next_skipped (H : A.Bounds) (hN : 11 * A.scale.width < A.scale.restartLength)
    (whole : Boundaries A f s e) (part : Boundaries A f s t) (hBefore : t < e) :
    SkippedAt A f t := by
  obtain ⟨n, hn, h⟩ := whole.index
  obtain ⟨j, hj, _⟩ := part.index
  have hI : StrictMono (boundaryAt A f s) := boundaryAt_increasing H hN
  have hb : j < n := hI.lt_iff_lt.mp (hj.symm ▸ hn.symm ▸ hBefore)
  exact hj ▸ h j hb

theorem Boundaries.next_fits (H : A.Bounds) (hN : 11 * A.scale.width < A.scale.restartLength)
    (whole : Boundaries A f s e) (part : Boundaries A f s t) (hBefore : t < e) :
    (A.evaluate f t).ending ≤ e := by
  obtain ⟨n, hn, _⟩ := whole.index
  obtain ⟨j, hj, _⟩ := part.index
  have hI : StrictMono (boundaryAt A f s) := boundaryAt_increasing H hN
  have hb : j < n := hI.lt_iff_lt.mp (hj.symm ▸ hn.symm ▸ hBefore)
  have hle := hI.monotone (Nat.succ_le_of_lt hb)
  simpa only [boundaryAt_succ, hn, hj] using hle


theorem Boundaries.drop_prefix (H : A.Bounds) (hN : 11 * A.scale.width < A.scale.restartLength)
    (whole : Boundaries A f s e) (part : Boundaries A f s t) (hBefore : t ≤ e) :
    Boundaries A f t e := by
  obtain ⟨n, hn, hSkip⟩ := whole.index
  obtain ⟨j, hj, _⟩ := part.index
  have hI : StrictMono (boundaryAt A f s) := boundaryAt_increasing H hN
  have hle : j ≤ n := hI.le_iff_le.mp (hj.symm ▸ hn.symm ▸ hBefore)
  have he (k : ℕ) : boundaryAt A f t k = boundaryAt A f s (j + k) := by
    induction k with
    | zero => simpa [Nat.add_zero] using hj.symm
    | succ k ih =>
      rw [show j + k.succ = (j + k).succ by omega, boundaryAt_succ, boundaryAt_succ, ih]
  have hm : j + (n - j) = n := Nat.add_sub_cancel' hle
  have hW := boundaries_of_index (f := f) (s := t) H hN (n - j) (fun k hk => by
    rw [he]
    exact hSkip _ (by omega))
  rwa [he, hm, hn] at hW

end StarHeight.DeepTracking
