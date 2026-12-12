module

public import StarHeight.DeepGrid

@[expose] public section

namespace StarHeight.DeepKeepGrid

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeDeep EpisodeEndpoint EpisodeTerminal EpisodeTerminal.Parameters
open DeepHead DeepFilter DeepStop DeepTracking DeepKeep DeepCross

variable {α V ι : Type*} [AddCommGroup V]
variable {A : Parameters α V} {f v : ℤ → α} {origin s q e : ℤ}

private theorem standard_restart_lower (B : A.Bounds) (H : StandardHead A f v s)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q)
    (hR : (A.evaluate f s).regular = false) :
    A.scale.restartLength - 20 * A.scale.width ≤ q - s := by
  let legal : (ℤ → α) → ℤ → Prop := fun _ _ => True
  let Δ : Set ℤ := ∅
  have S : Sender A f v legal Δ 0 s (A.center s - s) none false := by
    refine ⟨H.no_marker, H.good, H.seed, H.no_contact, by simp, by simp, ?_, trivial, by simp⟩
    intro i hi hi'
    simp only [data_plain, H.normalized] at hi'
    omega
  simpa only [H.normalized] using restart_disagreement_lower S B hq hR

theorem standard_exception_retains (B : A.Bounds) (H : StandardHead A f v s)
    (P : Positions ι) (i : ι) (G D : ℤ)
    (hN : A.scale.width ∣ A.scale.restartLength) (hEll : A.scale.stride ∣ A.scale.width)
    (hD : A.span + A.normalizationBound ≤ D)
    (hE : A.exceptional f s)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q)
    {O : Observation} (hO : O.position = q)
    (hAnchor : A.adjustedAnchor f v q ∈ O.anchors) :
    Retains ⟨A.scale.restartLength, A.scale.stride, G, D, A.lag⟩
      A.clock A.badClock P (s + P.offset i) O i := by
  obtain ⟨q', _, hq', _, _, hRound | ⟨_, hClock⟩⟩ :=
    exceptional_disagreement H.no_marker H.seed H.good hE
  all_goals have he := MarkerSearch.firstAfter_unique hq (mismatch_found hq').1; subst q'
  · apply retains_rounding hAnchor
    rw [hO, show q - (s + P.offset i) + P.offset i = q - s by ring]
    have hC := close_of_dvd hEll (A.scale.ordinaryFault_close B.bound_nonneg (B.width_pos A) hN hRound)
    rw [H.normalized] at hC
    have hMod : q - s - ((q - s) % A.scale.modulus) * A.scale.stride ≡ q - s [ZMOD A.scale.stride] := by
      apply Int.modEq_iff_dvd.mpr
      rw [show q - s - (q - s - ((q - s) % A.scale.modulus) * A.scale.stride) =
        ((q - s) % A.scale.modulus) * A.scale.stride by ring]
      exact dvd_mul_left _ _
    exact ((CloseMod.congr hMod).mp hC).mono hD
  · apply retains_clock hAnchor (c := 0) (.inl rfl)
    convert hClock using 2
    ring

/-- After an initial deep send, the true index remains available at every
later matching cut. Far from the restart grid, the disagreement must
belong to a skipped exceptional episode. -/
theorem grid_retains_index (B : A.Bounds) (P : Positions ι) (i : ι) (G D : ℤ)
    {Δ : Set ℤ} {I n bound : ℤ} {legal : (ℤ → α) → ℤ → Prop}
    {contact : Option ℤ} {middle : Bool}
    (H : Sender A f v legal Δ I s (P.offset i) contact middle)
    (hBounds : 11 * A.scale.width < A.scale.restartLength)
    (hRoom : 21 * A.scale.width ≤ G) (hBaseUpper : (data A f v s contact).base - A.normalize v s ≤ A.scale.width)
    (hCorrect : P.clockCorrection i = (data A f v s contact).clockCorrection)
    (hn : A.clock n = 0) (hNorm : ∀ z, n ∣ A.normalize v z - z)
    (hN : A.scale.width ∣ A.scale.restartLength) (hEll : A.scale.stride ∣ A.scale.width)
    (hClockPeriod : A.clock A.scale.restartLength = 0)
    (hBase : CloseMod A.scale.stride bound ((data A f v s contact).base - A.normalize v s))
    (hD : A.span + A.normalizationBound + bound ≤ D) (hD' : A.span + A.normalizationBound ≤ D)
    (hNoMarked : A.ζ f s = none → ∀ h, contact = some h → A.η f h = none)
    (hWhole : Boundaries A f origin e) (hStart : Boundaries A f origin s) (hs : s < e)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q)
    (hqBase : (data A f v s contact).base ≤ q) (hqEnd : q < e)
    (hCenter : A.center s - s ≤ G)
    (hStd : ∀ j : ℕ, 0 < j →
      (data A f v s contact).base + (j : ℤ) * A.scale.restartLength + G ≤ q →
      StandardHead A f v ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength))
    {O : Observation} (hO : O.position = q)
    (hAnchor : A.adjustedAnchor f v q ∈ O.anchors) :
    Retains ⟨A.scale.restartLength, A.scale.stride, G, D, A.lag⟩
      A.clock A.badClock P ((data A f v s contact).base + P.offset i) O i := by
  let base := (data A f v s contact).base
  let N := A.scale.restartLength
  let C := Scales.mk N A.scale.stride G D A.lag
  change Retains C A.clock A.badClock P (base + P.offset i) O i
  by_cases hNear : CloseMod N G (q - base)
  · apply retains_near hAnchor
    rw [hO, show q - (base + P.offset i) + P.offset i = q - base by ring]
    exact hNear
  have hπ := B.width_pos A
  have hNp : 0 < N := by dsimp [N]; omega
  let j₀ := (q - base) / N
  let j := j₀.toNat
  let r := (q - base) % N
  have hJ₀ : 0 ≤ j₀ := Int.ediv_nonneg (sub_nonneg.mpr hqBase) hNp.le
  have hJ : (j : ℤ) = j₀ := Int.toNat_of_nonneg hJ₀
  have hGrid : q - base = (j : ℤ) * N + r := by
    have he := Int.emod_add_mul_ediv (q - base) N
    dsimp only [j₀, r] at hJ ⊢
    rw [hJ, mul_comm ((q - base) / N)]
    omega
  have hr₀ : 0 ≤ r := Int.emod_nonneg _ hNp.ne'
  have hr₁ : r < N := Int.emod_lt_of_pos _ hNp
  have hg₀ : G < r := by
    by_contra! h
    refine hNear ⟨j, ?_⟩
    rwa [show q - base - (j : ℤ) * N = r by omega, abs_of_nonneg hr₀]
  have hg₁ : r < N - G := by
    by_contra! h
    refine hNear ⟨(j : ℤ) + 1, ?_⟩
    rw [add_mul, one_mul, show q - base - ((j : ℤ) * N + N) = r - N by omega,
      abs_of_nonpos (by omega)]
    omega
  by_cases hj : j = 0
  · have hR : ¬ (A.evaluate f s).regular = false := by
      intro h
      have hl := restart_disagreement_lower H B hq h
      have he : q - base = r := by simpa [hj] using hGrid
      dsimp only [N] at hg₁
      omega
    have hExc := (hWhole.next_skipped B hBounds hStart hs).resolve_left hR
    obtain ⟨q', _, hq', _, _, _⟩ := exceptional_disagreement H.no_marker H.seed H.good_head hExc
    have he := MarkerSearch.firstAfter_unique hq (mismatch_found hq').1
    subst q'
    exact initial_exception_retains B P i H hCorrect hn hNorm hN hEll hBase hD hNoMarked hExc hq' hO hAnchor
  · let t := base + (j : ℤ) * N
    have hG : t + G ≤ q := by dsimp [t]; omega
    have hT : StandardHead A f v t := hStd j (Nat.pos_of_ne_zero hj) hG
    have ht : Boundaries A f origin t := by
      apply grid_reaches B H hBounds hStart j (Nat.pos_of_ne_zero hj)
      · exact fun x hx hx' => agrees_before_first hq x hx (hx'.trans_le (by change t ≤ q; omega))
      · intro k hk hk'
        apply hStd k hk
        have hh : (k : ℤ) * N ≤ (j : ℤ) * N := by gcongr
        dsimp [N] at *
        omega
    have hMon : A.center s ≤ A.center t := by
      have ho : s ≤ t := by
        have hf := (sender_base_range B H).1
        have hh : N ≤ (j : ℤ) * N := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ j by omega) hNp.le
        change s - 5 * A.scale.width ≤ base at hf
        dsimp [t, N] at *
        omega
      unfold Parameters.center
      omega
    have hq₁ : A.center t ≤ q := by
      unfold Parameters.center at *
      omega
    have hqt : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center t) q :=
      ⟨hq.1, hq₁, fun x hx hx' => hq.2.2 x hx (hMon.trans hx')⟩
    have hsK : SkippedAt A f t := hWhole.next_skipped B hBounds ht (by omega)
    have hR : ¬ (A.evaluate f t).regular = false := by
      intro h
      have hh := standard_restart_lower B hT hqt h
      dsimp only [t, N] at hh
      dsimp only [N] at hGrid hg₁
      omega
    have hAt := standard_exception_retains B hT P i G D hN hEll hD'
      (hsK.resolve_left hR) hqt hO hAnchor
    have he := (retain_insert_blocks C A.clock A.badClock P (hEll.trans hN) hClockPeriod
      (base + P.offset i) j O i).mp
    apply he
    change Retains C A.clock A.badClock P (t + P.offset i) O i at hAt
    rw [show base + P.offset i + (j : ℤ) * C.N = t + P.offset i by dsimp [C, t]; ring]
    exact hAt

end StarHeight.DeepKeepGrid
