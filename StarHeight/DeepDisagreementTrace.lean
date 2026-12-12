module

public import StarHeight.DeepGridTrajectory

@[expose] public section

namespace StarHeight.DeepDisagreementTrace

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint
open DeepHead DeepStop DeepTracking DeepActual DeepPhysical DeepGridTrajectory

variable {α V : Type*} [AddCommGroup V]
variable {A : Parameters α V} {f v : ℤ → α} {origin s q e : ℤ}
variable {offset I : ℤ} {Δ : Set ℤ} {legal : (ℤ → α) → ℤ → Prop}
variable {contact : Option ℤ} {middle : Bool}

theorem endpoint_of_first_rule (B : A.Bounds)
    (S : Sender A f v legal Δ I s offset contact middle)
    (hN : 11 * A.scale.width < A.scale.restartLength) {G : ℤ}
    (hP : 0 ≤ offset)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q)
    (hCenter : A.center s - s ≤ G)
    (hStd : ∀ j : ℕ, 0 < j →
      (data A f v s contact).base + (j : ℤ) * A.scale.restartLength + G ≤ q →
      StandardHead A f v ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength))
    (P : Fields) (hMid : P.middle = middle)
    (hShift : P.row ≠ .marked → P.normalizedShift = (data A f v s contact).base - A.normalize v s)
    (hShiftBound : P.normalizedShift ≤ A.scale.width)
    (hMarked : P.row = .marked → A.normalize v s - 4 * A.scale.width ≤ (data A f v s contact).base)
    (j : ℕ)
    (hRoom : (data A f v s contact).base + (j : ℤ) * A.scale.restartLength + offset + G ≤ q)
    {next : ℤ → Prop} {kind : Kind} {b : ℤ}
    (hStop : Stops A f P ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength)
      G e next (some q) kind b)
    (hKind : kind = .tail ∨ kind = .middle) :
    (A.evaluate f (if j = 0 then s else (data A f v s contact).base + (j : ℤ) * A.scale.restartLength)).ending =
      b := by
  let base := (data A f v s contact).base
  let t := base + (j : ℤ) * A.scale.restartLength
  change t + offset + G ≤ q at hRoom
  change Stops A f P t G e next (some q) kind b at hStop
  by_cases hj : j = 0
  · have ht : t = base := by simp [t, hj]
    rw [ht] at hStop
    simp only [ite_eq_left hj]
    cases hStop with
    | tail hRange hTest =>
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
      have hu := upper_lt B (q - base)
      have hπ := B.width_pos A
      have hp : q < base + A.scale.stop := by unfold Scale.stop; omega
      exact initial_middle_end S (hMid ▸ hM) hq hp hEnd
    | absorb => simp at hKind
    | nextSender => simp at hKind
  simp only [ite_eq_right hj]
  have hStd' : StandardHead A f v t := hStd j (Nat.pos_of_ne_zero hj) (by change t + G ≤ q; omega)
  have hπ := B.width_pos A
  have ho : s ≤ t := by
    have hb := (sender_base_range B S).1
    have hr : A.scale.restartLength ≤ (j : ℤ) * A.scale.restartLength := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ j by omega) (by omega)
    dsimp [t, base] at *
    omega
  have hc : A.center s ≤ A.center t := by unfold Parameters.center; omega
  have hc' : A.center t ≤ q := by unfold Parameters.center at *; omega
  have hq' : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center t) q :=
    ⟨hq.1, hc', fun i hi hi' => hq.2.2 i hi (hc.trans hi')⟩
  cases hStop with
  | tail _ hTest => exact tail_at_standard B hStd' hShiftBound hTest hq'
  | middle _ _ hBefore hEnd => exact middle_at_standard hStd' B hq' hBefore hEnd
  | absorb => simp at hKind
  | nextSender => simp at hKind

/-- An aligned consumed origin is the sending origin or a standard grid point. -/
structure Aligned (A : Parameters α V) (f v : ℤ → α) (s base q z : ℤ) : Prop where
  seed : A.seed f (A.center z) = some v
  before : A.center z ≤ q
  phase : z = s ∨ ∃ j : ℕ, 0 < j ∧ z = base + (j : ℤ) * A.scale.restartLength ∧
    A.normalize v z = z

/-- At a disagreement stop the receiver has followed the true restart grid.
Every consumed origin has the original continuation as its seed, except
possibly an absorbed origin in the short range, where the absorption test
explicitly excludes a source for a delayed term. -/
theorem consumed_at_disagreement (B : A.Bounds)
    (S : Sender A f v legal Δ I s offset contact middle)
    (hN : 11 * A.scale.width < A.scale.restartLength) {G available : ℤ}
    (hG : 0 ≤ G) (hGmax : G ≤ A.scale.restartLength) (hP : 0 ≤ offset)
    (hWhole : Boundaries A f origin e) (hStart : Boundaries A f origin s) (hs : s < e)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q) (hqEnd : q < e)
    (hCenter : A.center s - s ≤ G)
    (hStd : ∀ j : ℕ, 0 < j →
      (data A f v s contact).base + (j : ℤ) * A.scale.restartLength + G ≤ q →
      StandardHead A f v ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength))
    (P : Fields) (hRow : P.row = (data A f v s contact).row) (hMid : P.middle = middle)
    (hShift : P.row ≠ .marked → P.normalizedShift = (data A f v s contact).base - A.normalize v s)
    (hShiftBound : P.normalizedShift ≤ A.scale.width)
    (hMarked : P.row = .marked → A.normalize v s - 4 * A.scale.width ≤ (data A f v s contact).base)
    (j : ℕ)
    (hRoom : (data A f v s contact).base + (j : ℤ) * A.scale.restartLength + offset + G ≤ q)
    {next : ℤ → Prop} {kind : Kind} {b : ℤ}
    (hStop : Stops A f P ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength)
      G available next (some q) kind b) :
    Boundaries A f origin b ∧
    (q < b ∨ kind = .nextSender ∧ q - b ≤ G) ∧
    ∀ z, Boundaries A f origin z → s ≤ z → z < b →
      Aligned A f v s (data A f v s contact).base q z ∨ ShortAbsorb A f z := by
  let base := (data A f v s contact).base
  let N := A.scale.restartLength
  let t := base + (j : ℤ) * N
  have hNp : 0 < N := by dsimp [N]; have := B.width_pos A; omega
  have htRoom : t + offset + G ≤ q := hRoom
  have hPure (n : ℕ) (hNear : base + (n : ℤ) * N ≤ q) :
      AgreesOn f v (A.center s) (base + (n : ℤ) * N) :=
    fun x hx hx' => DeepCross.agrees_before_first hq x hx (hx'.trans_le hNear)
  have hBefore (n : ℕ) (hNear : base + (n : ℤ) * N ≤ q) :
      ∀ i : ℕ, 0 < i → i < n → StandardHead A f v (base + (i : ℤ) * N) := by
    intro i hi hin
    apply hStd i hi
    have he : ((i : ℤ) + 1) * N ≤ (n : ℤ) * N :=
      mul_le_mul_of_nonneg_right (by omega) hNp.le
    rw [add_mul, one_mul] at he
    dsimp only [N] at *
    omega
  have hReach (n : ℕ) (hn : 0 < n) (hNear : base + (n : ℤ) * N ≤ q) :
      Boundaries A f origin (base + (n : ℤ) * N) :=
    grid_reaches B S hN hStart n hn (hPure n hNear) (hBefore n hNear)
  have hSeed (n : ℕ) (hn : 0 < n) (hNear : base + (n : ℤ) * N ≤ q)
      (z : ℤ) (hz : Boundaries A f origin z) (hz' : s ≤ z) (hz'' : z < base + (n : ℤ) * N) :
      Aligned A f v s base q z := by
    have he := phased_before_grid B S hN n hn (hPure n hNear) (hBefore n hNear) hStart z hz hz' hz''
    refine ⟨he.1, ?_, he.2⟩
    have hC : A.center z - z = A.center s - s := by unfold Parameters.center; ring
    by_cases hzz : z = s
    · rw [hzz]; exact hq.2.1
    · have hZ' := (hz.drop_prefix B hN hStart hz').index
      obtain ⟨m, hm, _⟩ := hZ'
      have hm₀ : 0 < m := by
        by_contra! h
        have h0 : m = 0 := by omega
        rw [h0, boundaryAt_zero] at hm
        exact hzz hm.symm
      have hm' := boundaryAt_eq B S hN n (hPure n hNear) (hBefore n hNear)
      have hmn : m < n := by
        have he := (boundaryAt_increasing B hN (f := f) (s := s)).lt_iff_lt.mp
          (show boundaryAt A f s m < boundaryAt A f s n by rwa [hm, hm' n hn le_rfl])
        exact he
      have hzz' : z = base + (m : ℤ) * N := hm.symm.trans (hm' m hm₀ hmn.le)
      have hg : ((m : ℤ) + 1) * N ≤ (n : ℤ) * N := mul_le_mul_of_nonneg_right (by omega) hNp.le
      rw [add_mul, one_mul] at hg
      have hGG : G ≤ N := hGmax
      omega
  have hPivot : t + N = base + ((j + 1 : ℕ) : ℤ) * N := by dsimp [t]; ring
  have hBound := disagreement_stop_on_boundary B S hN hG hGmax hP hWhole hStart hs hq hqEnd hCenter
    hStd P hRow hMid hShift hShiftBound hMarked j hRoom hStop
  refine ⟨hBound, ?_, ?_⟩
  · change Stops A f P t G available next (some q) kind b at hStop
    cases hStop with
    | tail hRange hTest =>
      left
      unfold tailEnd
      have hp := B.width_pos A
      split <;> dsimp only [N] at * <;> omega
    | middle _ _ _ hb =>
      exact .inl (DeepBounds.unmarked_endpoint_after B hb)
    | absorb _ _ hInside _ _ => exact .inl hInside
    | nextSender _ _ hShort _ => exact .inr ⟨rfl, hShort⟩
  · intro z hz hsz hzb
    by_cases hFirst : kind = .tail ∨ kind = .middle
    · have hEnd := endpoint_of_first_rule B S hN hP
        hq hCenter hStd P hMid hShift hShiftBound hMarked j hRoom hStop hFirst
      by_cases hj : j = 0
      · have hb : b = (A.evaluate f s).ending := by simpa only [ite_eq_left hj] using hEnd.symm
        have hzs := (consumed_split B hN hStart hz hb hzb).resolve_left (not_lt_of_ge hsz)
        subst z
        exact .inl ⟨S.seed, hq.2.1, .inl rfl⟩
      · have hJ := Nat.pos_of_ne_zero hj
        have ht : t ≤ q := by omega
        have hEnd' : (A.evaluate f t).ending = b := by simpa only [ite_eq_right hj] using hEnd
        have hT := hReach j hJ ht
        rcases consumed_split B hN hT hz hEnd'.symm hzb with hz' | rfl
        · exact .inl (hSeed j hJ ht z hz hsz hz')
        · have hStd' := hStd j hJ (show t + G ≤ q by omega)
          have hCenter' : A.center t ≤ q := by unfold Parameters.center at *; omega
          exact .inl ⟨hStd'.seed, hCenter', .inr ⟨j, hJ, rfl, hStd'.normalized⟩⟩
    · change Stops A f P t G available next (some q) kind b at hStop
      cases hStop with
      | tail => simp at hFirst
      | middle => simp at hFirst
      | absorb hLo hHi hInside hSkip hShort =>
        have hNear : base + ((j + 1 : ℕ) : ℤ) * N ≤ q := by rw [← hPivot]; dsimp only [N] at *; omega
        have hp : Boundaries A f origin (t + N) := hPivot ▸ hReach (j + 1) (Nat.succ_pos _) hNear
        rcases consumed_split B hN hp hz rfl hzb with hz' | rfl
        · exact .inl (hSeed (j + 1) (Nat.succ_pos _) hNear z hz hsz (by rwa [← hPivot]))
        · by_cases h : q - (t + N) ≤ G
          · exact .inr (hShort h)
          · have hStd' := hStd (j + 1) (Nat.succ_pos _) (by rw [← hPivot]; omega)
            have hCenter' : A.center (t + N) ≤ q := by unfold Parameters.center at *; omega
            exact .inl ⟨by rw [hPivot]; exact hStd'.seed, hCenter',
              .inr ⟨j + 1, Nat.succ_pos _, hPivot, by rw [hPivot]; exact hStd'.normalized⟩⟩
      | nextSender hLo hHi hShort hFollow =>
        have hNear : base + ((j + 1 : ℕ) : ℤ) * N ≤ q := by rw [← hPivot]; dsimp only [N] at *; omega
        exact .inl (hSeed (j + 1) (Nat.succ_pos _) hNear z hz hsz (by rwa [← hPivot]))

end StarHeight.DeepDisagreementTrace
