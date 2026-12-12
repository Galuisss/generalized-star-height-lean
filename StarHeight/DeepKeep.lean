module

public import StarHeight.DeepTracking

@[expose] public section

namespace StarHeight.DeepKeep

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeDeep EpisodeEndpoint EpisodeTerminal EpisodeTerminal.Parameters
open DeepHead DeepFilter

variable {α V ι : Type*} [AddCommGroup V]
variable {A : Parameters α V} {f v : ℤ → α}
variable {s q : ℤ}

theorem marked_contact_has_large {h H : ℤ}
    (hWide : (A.searches.B - 1) * A.searches.S + H ≤ 2 * A.searches.d)
    (hNear : |h - s| ≤ H) (hMarker : A.η f h ≠ none) : A.ζ f s ≠ none := by
  apply EndSearch.nested A.searches.B_pos A.searches.S_nonneg (H := H) _ _ hMarker
  · linarith
  · have he : A.center s - A.center h = s - h := by unfold Parameters.center; ring
    rwa [he, abs_sub_comm]

theorem clock_eq_of_modEq (φ : ℤ →+ V) {n x y : ℤ}
    (hn : φ n = 0) (he : x ≡ y [ZMOD n]) : φ x = φ y := by
  obtain ⟨j, hj⟩ := Int.modEq_iff_dvd.mp he
  have h₁ : y = x + j • n := by
    change y = x + j * n
    rw [mul_comm j n]
    omega
  simp only [h₁, map_add, map_zsmul, hn, zsmul_zero, add_zero]

theorem unmarked_regular_data (hη : A.η f s = none) (hseed : A.seed f (A.center s) = some v)
    (hreg : (A.evaluate f s).regular = true) :
    ∃ q b, A.nextMismatch f v (A.center s) (A.normalize v s) = some q ∧
      A.scale.unmarkedEnd (A.normalize v s) q = some b ∧ (A.evaluate f s).disagreement = some q ∧
      (A.evaluate f s).ending = b ∧
      ((A.evaluate f s).endFault ↔
        A.scale.ordinaryFault A.span A.normalizationBound (decide (A.normalize v s = s))
          (q - A.normalize v s)) := by
  have he : A.evaluate f s = A.unmarked f s v := by simp [Parameters.evaluate, hη, hseed]
  rw [he] at hreg ⊢
  cases hq : A.nextMismatch f v (A.center s) (A.normalize v s) with
  | none => simp [Parameters.unmarked, hq, Parameters.restart] at hreg
  | some q =>
    cases hb : A.scale.unmarkedEnd (A.normalize v s) q with
    | none => simp [Parameters.unmarked, hq, hb, Parameters.restart] at hreg
    | some b => exact ⟨q, b, rfl, hb, by simp [Parameters.unmarked, hq, hb]⟩

theorem regular_distance_upper (H : A.Bounds) {base b : ℤ}
    (he : A.scale.unmarkedEnd base q = some b) :
    q - base < A.scale.restartLength - 19 * A.scale.width := by
  have hT := DeepTracking.upper_lt H (q - base)
  have hlower : A.scale.lower ((q - base) % A.scale.modulus) <
      A.scale.upper ((q - base) % A.scale.modulus) := by
    have hp := H.width_pos A
    unfold Scale.lower Scale.upper
    omega
  dsimp only [Scale.unmarkedEnd] at he
  split at he
  · rename_i ht
    omega
  · split at he
    · rename_i ht
      omega
    · simp at he

/-- At a non-head exceptional episode, the true disagreement is either a
rounding fault or a bad clock at the adjusted disagreement. -/
theorem exceptional_disagreement (hη : A.η f s = none)
    (hSeed : A.seed f (A.center s) = some v) (hHead : ¬ A.headFault f s)
    (hE : A.exceptional f s) :
    ∃ q b, A.nextMismatch f v (A.center s) (A.normalize v s) = some q ∧
      A.scale.unmarkedEnd (A.normalize v s) q = some b ∧
      (A.evaluate f s).ending = b ∧
      (A.scale.ordinaryFault A.span A.normalizationBound (decide (A.normalize v s = s))
        (q - A.normalize v s) ∨
      (A.ζ f s = none ∧ A.clock (A.adjustedAnchor f v q - (s + A.lag)) ∈ A.badClock)) := by
  obtain ⟨hr, hH | hBad | hEnd⟩ := hE
  · exact (hHead hH).elim
  · obtain ⟨q, b, hq, hb, _, hend, _⟩ := unmarked_regular_data hη hSeed hr
    have hEval : A.evaluate f s = A.unmarked f s v := by simp [Parameters.evaluate, hη, hSeed]
    simp only [hEval, Parameters.unmarked, hq, hb] at hBad
    cases hζ : A.ζ f s with
    | none => exact ⟨q, b, hq, hb, hend, .inr ⟨rfl, by simpa [hζ] using hBad⟩⟩
    | some z =>
      apply False.elim
      apply hHead
      exact .inr (.inr (.inr ⟨z, hζ, by simpa [hζ] using hBad⟩))
  · obtain ⟨q, b, hq, hb, _, hend, hFault⟩ := unmarked_regular_data hη hSeed hr
    exact ⟨q, b, hq, hb, hend, .inl (hFault.mp hEnd)⟩

/-- No full matching block can fit after the cut of an exceptional episode. -/
theorem exceptional_before_block (H : A.Bounds)
    {sstar base b : ℤ}
    (hBase : sstar - 5 * A.scale.width ≤ base)
    (he : A.scale.unmarkedEnd sstar q = some b) :
    q < base + A.scale.restartLength := by
  have hq := regular_distance_upper H he
  have hπ := H.width_pos A
  omega


/-- The test used for the true index at the first exceptional cut. -/
theorem initial_exception_test (HB : A.Bounds) {offset : ℤ} {Δ : Set ℤ} {I D n bound : ℤ}
    {legal : (ℤ → α) → ℤ → Prop} {contact : Option ℤ} {middle : Bool}
    (H : Sender A f v legal Δ I s offset contact middle)
    (hn : A.clock n = 0) (hNorm : ∀ z, n ∣ A.normalize v z - z)
    (hN : A.scale.width ∣ A.scale.restartLength) (hEll : A.scale.stride ∣ A.scale.width)
    (hBase : CloseMod A.scale.stride bound
      ((data A f v s contact).base - A.normalize v s))
    (hD : A.span + A.normalizationBound + bound ≤ D)
    (hNoMarked : A.ζ f s = none → ∀ h, contact = some h → A.η f h = none)
    (hE : A.exceptional f s)
    (hq : A.nextMismatch f v (A.center s) (A.normalize v s) = some q) :
    CloseMod A.scale.stride D (q - (data A f v s contact).base) ∨
      A.clock (A.adjustedAnchor f v q - (data A f v s contact).base +
        (data A f v s contact).clockCorrection - A.lag) ∈ A.badClock := by
  obtain ⟨q', b, hq', _, _, hf | ⟨hζ, hBad⟩⟩ :=
    exceptional_disagreement H.no_marker H.seed H.good_head hE
  all_goals have he := Option.some.inj (hq'.symm.trans hq); subst q'
  · left
    have hc := rounding_retain_of_fault HB.bound_nonneg (HB.width_pos A) hN hEll hf hBase
    have he : q - (data A f v s contact).base =
      q - A.normalize v s - ((data A f v s contact).base - A.normalize v s) := by ring
    rw [he]
    exact hc.mono hD
  · right
    cases ht : contact with
    | none =>
      rw [data_plain]
      have hCong := clock_eq_of_modEq A.clock hn (plain_clock A (q := A.adjustedAnchor f v q) (hNorm s))
      change A.clock (A.adjustedAnchor f v q - A.normalize v s + 0 - A.lag) ∈ A.badClock
      rw [add_zero, map_sub, ← hCong, ← map_sub]
      convert hBad using 2
      ring
    | some h =>
      have hη := hNoMarked hζ h ht
      rw [data_unmarked A hη]
      have hCong := clock_eq_of_modEq A.clock hn
        (contact_clock A (q := A.adjustedAnchor f v q) (s := s) (hNorm h))
      change A.clock (A.adjustedAnchor f v q - A.normalize v h + (h - s) - A.lag) ∈ A.badClock
      rw [map_sub, ← hCong, ← map_sub]
      convert hBad using 2
      ring

/-- The initial non-head exceptional disagreement keeps the sending index,
by either the compensated clock or the rough endpoint residue. -/
theorem initial_exception_retains (HB : A.Bounds) (P : Positions ι) (i : ι)
    {Δ : Set ℤ} {I G D n bound : ℤ} {legal : (ℤ → α) → ℤ → Prop}
    {contact : Option ℤ} {middle : Bool}
    (H : Sender A f v legal Δ I s (P.offset i) contact middle)
    (hCorrect : P.clockCorrection i = (data A f v s contact).clockCorrection)
    (hn : A.clock n = 0) (hNorm : ∀ z, n ∣ A.normalize v z - z)
    (hN : A.scale.width ∣ A.scale.restartLength) (hEll : A.scale.stride ∣ A.scale.width)
    (hBase : CloseMod A.scale.stride bound
      ((data A f v s contact).base - A.normalize v s))
    (hD : A.span + A.normalizationBound + bound ≤ D)
    (hNoMarked : A.ζ f s = none → ∀ h, contact = some h → A.η f h = none)
    (hE : A.exceptional f s)
    (hq : A.nextMismatch f v (A.center s) (A.normalize v s) = some q)
    {O : Observation} (hO : O.position = q)
    (hAnchor : A.adjustedAnchor f v q ∈ O.anchors) :
    let C := Scales.mk A.scale.restartLength A.scale.stride G D A.lag
    Retains C A.clock A.badClock P ((data A f v s contact).base + P.offset i) O i := by
  dsimp only
  rcases initial_exception_test HB H hn hNorm hN hEll hBase hD hNoMarked hE hq with hf | hBad
  · apply retains_rounding hAnchor
    rw [hO, show q - ((data A f v s contact).base + P.offset i) + P.offset i =
      q - (data A f v s contact).base by ring]
    exact hf
  · apply retains_clock hAnchor (c := (data A f v s contact).clockCorrection) (.inr hCorrect.symm)
    rw [show A.adjustedAnchor f v q - ((data A f v s contact).base + P.offset i) + P.offset i =
      A.adjustedAnchor f v q - (data A f v s contact).base by ring]
    exact hBad

end StarHeight.DeepKeep
