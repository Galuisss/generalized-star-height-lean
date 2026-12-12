module

public import StarHeight.DeepDisagreementTrace

@[expose] public section

namespace StarHeight.DeepDisagreementTrace

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint
open DeepHead DeepStop DeepTracking DeepGridTrajectory

variable {α V : Type*} [AddCommGroup V]
variable {A : Parameters α V} {f v : ℤ → α} {origin s q b : ℤ}
variable {offset I : ℤ} {Δ : Set ℤ} {legal : (ℤ → α) → ℤ → Prop}
variable {contact : Option ℤ} {middle : Bool}

/-- The short-overrun join and the absorbing case both contain a genuine
full restart grid through the origin of the next episode. -/
theorem overrun_grid (B : A.Bounds)
    (S : Sender A f v legal Δ I s offset contact middle)
    (hN : 11 * A.scale.width < A.scale.restartLength) {G available : ℤ}
    (hG : G ≤ A.scale.restartLength) (hStart : Boundaries A f origin s)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q)
    (hStd : ∀ j : ℕ, 0 < j →
      (data A f v s contact).base + (j : ℤ) * A.scale.restartLength + G ≤ q →
      StandardHead A f v ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength))
    (P : Fields) {j : ℕ} {next : ℤ → Prop} {kind : Kind}
    (hStop : Stops A f P ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength)
      G available next (some q) kind b)
    (hCase : kind = .absorb ∨ kind = .nextSender) :
    let base := (data A f v s contact).base
    let pivot := base + ((j + 1 : ℕ) : ℤ) * A.scale.restartLength
    pivot ≤ q ∧ AgreesOn f v (A.center s) pivot ∧
    (∀ n : ℕ, 0 < n → n ≤ j+1 →
      boundaryAt A f s n = base + (n : ℤ) * A.scale.restartLength ∧
      Boundaries A f origin (base + (n : ℤ) * A.scale.restartLength)) := by
  let base := (data A f v s contact).base
  let N := A.scale.restartLength
  change base + ((j + 1 : ℕ) : ℤ) * N ≤ q ∧ _ ∧ _
  have hπ := B.width_pos A
  have hPos : 0 < N := by dsimp only [N]; omega
  have hPivot : base + ((j+1 : ℕ) : ℤ)*N ≤ q := by
    have hBound : N ≤ q - (base + (j : ℤ)*N) := by
      cases hStop with
      | tail => simp at hCase
      | middle => simp at hCase
      | absorb h _ _ _ _ => exact h
      | nextSender h _ _ _ => exact h
    push_cast
    rw [add_mul, one_mul]
    omega
  have hMono (i n : ℕ) (hin : i ≤ n) : (i : ℤ)*N ≤ (n : ℤ)*N :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hin) hPos.le
  have hPure (n : ℕ) (hn : n ≤ j+1) : AgreesOn f v (A.center s) (base + (n : ℤ)*N) :=
    fun x hx hx' => DeepCross.agrees_before_first hq x hx (by have := hMono n (j+1) hn; omega)
  have hStd' (n : ℕ) (hn : n ≤ j+1) :
      ∀ i : ℕ, 0 < i → i < n → StandardHead A f v (base + (i : ℤ)*N) := by
    intro i hi hIn
    apply hStd i hi
    change base + (i : ℤ)*N + G ≤ q
    have hh := hMono (i+1) n (by omega)
    have he := hMono n (j+1) hn
    rw [Nat.cast_succ, add_mul, one_mul] at hh
    have hG' : G ≤ N := hG
    omega
  exact ⟨hPivot, hPure (j+1) le_rfl, fun n hn hn' =>
    ⟨boundaryAt_eq B S hN (j+1) (hPure (j+1) le_rfl) (hStd' (j+1) le_rfl) n hn hn',
      grid_reaches B S hN hStart n hn (hPure n hn') (hStd' n hn')⟩⟩


theorem disagreement_stop_fits (B : A.Bounds)
    (S : Sender A f v legal Δ I s offset contact middle)
    (hN : 11 * A.scale.width < A.scale.restartLength) {G available e : ℤ}
    (hG : 0 ≤ G) (hGmax : G ≤ A.scale.restartLength) (hOffset : 0 ≤ offset)
    (hStart : Boundaries A f origin s) (hWhole : Boundaries A f origin e) (hs : s < e)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q) (he : q < e)
    (hCenter : A.center s - s ≤ G)
    (hStd : ∀ j : ℕ, 0 < j →
      (data A f v s contact).base + (j : ℤ) * A.scale.restartLength + G ≤ q →
      StandardHead A f v ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength))
    (P : Fields) (hMid : P.middle = middle)
    (hShift : P.row ≠ .marked → P.normalizedShift = (data A f v s contact).base - A.normalize v s)
    (hShiftBound : P.normalizedShift ≤ A.scale.width)
    (hMarked : P.row = .marked → A.normalize v s - 4*A.scale.width ≤ (data A f v s contact).base)
    {j : ℕ}
    (hRoom : (data A f v s contact).base + (j : ℤ) * A.scale.restartLength + offset + G ≤ q)
    {next : ℤ → Prop} {kind : Kind}
    (hStop : Stops A f P ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength)
      G available next (some q) kind b) : b ≤ e := by
  let base := (data A f v s contact).base
  let t := base + (j : ℤ)*A.scale.restartLength
  let pivot := base + ((j+1 : ℕ) : ℤ)*A.scale.restartLength
  have hEq : t + A.scale.restartLength = pivot := by dsimp only [t,pivot]; push_cast; ring
  by_cases hFirst : kind = .tail ∨ kind = .middle
  · have hb := endpoint_of_first_rule B S hN hOffset hq hCenter hStd P hMid hShift hShiftBound
      hMarked j hRoom hStop hFirst
    by_cases hj : j = 0
    · have hb' : (A.evaluate f s).ending = b := by simpa only [ite_eq_left hj] using hb
      rw [← hb']
      exact hWhole.next_fits B hN hStart hs
    · have hPos := Nat.pos_of_ne_zero hj
      have ht : t ≤ q := by change t + offset + G ≤ q at hRoom; omega
      have ht' := DeepPhysical.reaches_grid_before_mismatch B S hN hGmax hStart hq hStd j hPos ht
      have hb' : (A.evaluate f t).ending = b := by simpa only [ite_eq_right hj] using hb
      rw [← hb']
      exact hWhole.next_fits B hN ht' (ht.trans_lt he)
  · have hCase : kind = .absorb ∨ kind = .nextSender := by
      cases hStop with
      | tail => exact (hFirst (.inl rfl)).elim
      | middle => exact (hFirst (.inr rfl)).elim
      | absorb => exact .inl rfl
      | nextSender => exact .inr rfl
    obtain ⟨hPivot,_,hGrid⟩ := overrun_grid B S hN hGmax hStart hq hStd P hStop hCase
    have hReach : Boundaries A f origin pivot := (hGrid _ (Nat.succ_pos _) le_rfl).2
    have hBound : pivot < e := (show pivot ≤ q from hPivot).trans_lt he
    change Stops A f P t G available next (some q) kind b at hStop
    cases hStop with
    | tail => exact (hFirst (.inl rfl)).elim
    | middle => exact (hFirst (.inr rfl)).elim
    | absorb _ _ _ _ _ =>
      rw [hEq]
      exact hWhole.next_fits B hN hReach hBound
    | nextSender =>
      rw [hEq]
      exact hBound.le

end StarHeight.DeepDisagreementTrace
