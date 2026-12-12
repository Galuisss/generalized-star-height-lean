module

public import StarHeight.DeepPhysical
public import StarHeight.EpisodeEarlyReject

@[expose] public section

namespace StarHeight.DeepFromDeep

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeDeep EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint
open DeepExclusion DeepHead DeepCross DeepFilter DeepStop DeepTracking DeepKeep DeepRounding

variable {α V ι : Type*} [AddCommGroup V]
variable {A : Parameters α V} {f v : ℤ → α} {s k q b : ℤ}
variable {Δ : Set ℤ} {I offset : ℤ} {contact : Option ℤ} {middle : Bool}
variable {legal : (ℤ → α) → ℤ → Prop}

/-- The fixed early receiver table sees the same fine test when the deep
offset is replaced by its representative modulo the endpoint width. -/
theorem fine_congr (S : Scale) {D z z' a b : ℤ}
    (hMod : S.modulus ∣ S.width) (h : z ≡ z' [ZMOD S.width]) :
    Fine S D z a b ↔ Fine S D z' a b := by
  have h' := h.add (Int.ModEq.refl a)
  have he : (z + a) % S.modulus = (z' + a) % S.modulus := h'.of_dvd hMod
  unfold Fine
  rw [he]
  exact CloseMod.congr (h'.sub (Int.ModEq.refl _))

/-- Compensate the actual endpoint test in each of the three sending rows. -/
theorem initial_exception_fine (B : A.Bounds)
    (S : Sender A f v legal Δ I s offset contact middle)
    (hN : A.scale.width ∣ A.scale.restartLength)
    (hStride : A.scale.stride ≡ 1 [ZMOD A.scale.modulus])
    (hNorm : ∀ z, A.scale.modulus ∣ A.normalize v z - z)
    {H D : ℤ} (hD : A.span + 2 * A.normalizationBound + H ≤ D) (hH : 0 ≤ H)
    (hMarker : ∀ h m, contact = some h → A.η f h = some m → |m - h| ≤ H)
    (hFault : A.scale.ordinaryFault A.span A.normalizationBound (decide (A.normalize v s = s))
      (q - A.normalize v s)) :
    Fine A.scale D (q - (data A f v s contact).base)
      (data A f v s contact).roundShift (data A f v s contact).roundResidue := by
  have hπ := B.width_pos A
  have hU := B.bound_nonneg
  cases hc : contact with
  | none =>
    simp only [data_plain]
    exact fine_plain A.scale hU hπ hN (by omega) hFault
  | some h =>
    have hs' := B.normalization v s
    cases hm : A.η f h with
    | none =>
      simp only [data_unmarked A hm]
      have hh := B.normalization v h
      have hSh : |(A.normalize v s - s) - (A.normalize v h - h)| ≤ A.normalizationBound :=
        abs_le.mpr ⟨by omega, by omega⟩
      have hF := fine_unmarked A.scale (s := s) (h := h) hU hπ hN (hNorm s) (hNorm h) hSh (by omega : A.span + 2*A.normalizationBound ≤ D) hFault
      convert hF using 1
      omega
    | some m =>
      simp only [data_marked A hm]
      have hv := S.auxiliary_agrees h m hc hm
      have hDiv := marked_base_dvd A B (h := h) hv hStride (hNorm _)
      have hr := B.normalization v (A.scale.markedBase h m)
      have hSh : |(A.normalize v s - s) -
        (A.normalize v (A.scale.markedBase h m) - A.scale.markedBase h m)| ≤ A.normalizationBound :=
        abs_le.mpr ⟨by omega, by omega⟩
      have hF := fine_marked A (s := s) hU hπ hN hv (hNorm s) hDiv hSh (hMarker h m hc hm) hD hFault
      convert hF using 1
      omega

/-- If the required prefix is present, a legal large template hits the
preliminary early veto, while a legal small template must expose its first
disagreement and pass both compensated filters. -/
theorem early_rejected_after_matching {J : Finset ι} {P : Positions ι}
    {oneSided : (ℤ → α) → ℤ → Prop} {d M₀ : ℕ} {D : ℤ}
    (hM : d ^ 2 ≤ M₀) (hLegal : legal v k)
    (hClass : ShortPeriod d v ∨
      (legal v k → AgreesOn f v k (k + (M₀ : ℤ)) → oneSided f k))
    (hPure : AgreesOn f v k (k + (M₀ : ℤ)))
    (hStop : (AgreesOn f v k b) ∨
      ∃ q, MarkerSearch.FirstAfter {x | f x ≠ v x} k q ∧
        (66 * A.scale.restartLength ≤ 100 * (q - k) ∨
          (∃ i ∈ J, ∃ c, (c = 0 ∨ c = P.clockCorrection i) ∧
            A.clock (A.adjustedAnchor f v q - k + P.offset i + c - A.lag) ∈ A.badClock) ∨
          (∃ i ∈ J, ∃ a b, ((a = 0 ∧ b = 0) ∨ (a = P.roundShift i ∧ b = P.roundResidue i)) ∧
            Fine A.scale D (q - k + P.offset i) a b))) :
    ¬ EarlyAccept A J P oneSided f k b d M₀ D := by
  rcases hClass with hSmall | hLarge
  · intro h
    have hSeed : ShortContinuation d M₀ f k v := ⟨hSmall, hPure⟩
    rcases hStop with hNo | ⟨q, hq, hReason⟩
    · have hPos : 0 < A.adjustLength :=
        (pow_pos (by have := A.searches.d_ge; omega : 0 < A.searches.d) 2).trans_le A.adjustMin
      exact early_small_rejected_at_end hM hSeed hNo hPos h.2
    · exact early_small_rejected hM hSeed hq hReason h.2
  · exact early_large_rejected (hLarge hLegal hPure)


/-- Geometric evidence for an early veto on a matched deep continuation. -/
def VetoReason (A : Parameters α V) (J : Finset ι) (T : Positions ι)
    (D : ℤ) (f v : ℤ → α) (l q : ℤ) : Prop :=
  66 * A.scale.restartLength ≤ 100 * (q - l) ∨
    (∃ i ∈ J, ∃ c, (c = 0 ∨ c = T.clockCorrection i) ∧
      A.clock (A.adjustedAnchor f v q - l + T.offset i + c - A.lag) ∈ A.badClock) ∨
    ∃ i ∈ J, ∃ a b, ((a = 0 ∧ b = 0) ∨ (a = T.roundShift i ∧ b = T.roundResidue i)) ∧
      DeepRounding.Fine A.scale D (q - l + T.offset i) a b

/-- A checked early receiver cannot continue a true deep phase at the
current matching cut. The same lemma applies at a later grid start with
zero clock and rounding compensations. -/
theorem matched_join_reason (B : A.Bounds)
    (S : Sender A f v legal Δ I s offset contact middle)
    (hSkip : SkippedAt A f s)
    (hCut : k = (data A f v s contact).base + offset)
    (hCenter : A.center s ≤ k)
    (hq : MarkerSearch.FirstAfter {x | f x ≠ v x} (A.center s) q)
    {J : Finset ι} {P : Positions ι} {i : ι} (hi : i ∈ J)
    {M₀ : ℕ} {D D₀ H K n baseBound : ℤ}
    (hSize : 100 * (M₀ : ℤ) ≤ 66 * A.scale.restartLength)
    (hBaseUpper : (data A f v s contact).base - A.normalize v s ≤ A.scale.width)
    (hWindow : 100 * offset < 30 * A.scale.restartLength)
    (hWidths : 2100 * A.scale.width ≤ 4 * A.scale.restartLength)
    (hKnown : |A.adjustedAnchor f v q - q| ≤ K ∧ q ≤ A.adjustedAnchor f v q)
    (hGood : ∀ z, 0 ≤ z → z ≤ (M₀ : ℤ) + K →
      A.clock (z + offset + (data A f v s contact).clockCorrection - A.lag) ∉ A.badClock)
    (hSep : ¬ CloseMod A.scale.stride (D₀ + M₀) offset)
    (hn : A.clock n = 0)
    (hNorm : ∀ z, n ∣ A.normalize v z - z)
    (hNormMod : ∀ z, A.scale.modulus ∣ A.normalize v z - z)
    (hN : A.scale.width ∣ A.scale.restartLength) (hEll : A.scale.stride ∣ A.scale.width)
    (hStride : A.scale.stride ≡ 1 [ZMOD A.scale.modulus])
    (hBaseClose : CloseMod A.scale.stride baseBound
      ((data A f v s contact).base - A.normalize v s))
    (hD₀ : A.span + A.normalizationBound + baseBound ≤ D₀)
    (hNoMarked : A.ζ f s = none → ∀ h, contact = some h → A.η f h = none)
    (hD : A.span + 2 * A.normalizationBound + H ≤ D) (hH : 0 ≤ H)
    (hMarker : ∀ h m, contact = some h → A.η f h = some m → |m - h| ≤ H)
    (hClockData : (data A f v s contact).clockCorrection = 0 ∨
      (data A f v s contact).clockCorrection = P.clockCorrection i)
    (hFineData : ((data A f v s contact).roundShift = 0 ∧ (data A f v s contact).roundResidue = 0) ∨
      ((data A f v s contact).roundShift = P.roundShift i ∧
        (data A f v s contact).roundResidue = P.roundResidue i))
    (hClockOff : offset ≡ P.offset i [ZMOD n]) :
    k + (M₀ : ℤ) ≤ q ∧ (offset ≡ P.offset i [ZMOD A.scale.width] → VetoReason A J P D f v k q) := by
  let base := (data A f v s contact).base
  have hPrior : AgreesOn f v (A.center s) k := by simpa only [hCut] using S.continuation
  have hqK := DeepJoin.firstAfter_cut hq hCenter hPrior
  have hRoom : k + M₀ ≤ q := by
    rcases hSkip with hRestart | hE
    · have hLong := restart_long_after_cut S B hq hRestart hBaseUpper hWindow hWidths
      omega
    · obtain ⟨q', b', hq', _, _, _⟩ := exceptional_disagreement S.no_marker S.seed S.good_head hE
      have he := MarkerSearch.firstAfter_unique hq (mismatch_found hq').1
      subst q'
      rcases initial_exception_test B S hn hNorm hN hEll hBaseClose hD₀ hNoMarked hE hq'
        with hRound | hBad
      · by_contra! hShort
        apply hSep
        have hClose : CloseMod A.scale.stride (M₀ : ℤ) (q - k) := ⟨0, by
          simp only [zero_mul, sub_zero, abs_of_nonneg (sub_nonneg.mpr hqK.2.1)]
          omega⟩
        have hx := hRound.sub hClose
        convert hx using 1
        omega
      · by_contra! hShort
        apply hGood (A.adjustedAnchor f v q - k) (by have := hqK.2.1; omega) (by
          have := (abs_le.mp hKnown.1).2
          omega)
        convert hBad using 2
        omega
  refine ⟨hRoom, fun hFineOff => ?_⟩
  unfold VetoReason
  rcases hSkip with hRestart | hE
  · exact .inl (by have := restart_long_after_cut S B hq hRestart hBaseUpper hWindow hWidths; omega)
  · obtain ⟨q', b', hq', _, _, hRound | ⟨hζ, hClock⟩⟩ :=
      exceptional_disagreement S.no_marker S.seed S.good_head hE
    all_goals have he := MarkerSearch.firstAfter_unique hq (mismatch_found hq').1; subst q'
    · right; right
      refine ⟨i, hi, _, _, hFineData, ?_⟩
      have hf := initial_exception_fine B S hN hStride hNormMod hD hH hMarker hRound
      have hMod : A.scale.modulus ∣ A.scale.width := B.width ▸ dvd_mul_right _ _
      have hCong : q - k + offset ≡ q - k + P.offset i [ZMOD A.scale.width] :=
        (Int.ModEq.refl (q - k)).add hFineOff
      apply (fine_congr A.scale hMod hCong).mp
      simpa only [show q - k + offset = q - base by dsimp only [base]; omega] using hf
    · right; left
      let c := (data A f v s contact).clockCorrection
      refine ⟨i, hi, c, hClockData, ?_⟩
      have hBad : A.clock (A.adjustedAnchor f v q - base + c - A.lag) ∈ A.badClock := by
        cases ht : contact with
        | none =>
          have he := DeepHead.plain_clock A (q := A.adjustedAnchor f v q) (hNorm s)
          have hEq := clock_eq_of_modEq A.clock hn (he.sub (Int.ModEq.refl A.lag))
          simp only [base, c, ht, data_plain, add_zero]
          rw [← hEq, sub_sub]
          exact hClock
        | some h =>
          have hη := hNoMarked hζ h ht
          have he := DeepHead.contact_clock A (q := A.adjustedAnchor f v q) (s := s) (hNorm h)
          have hEq := clock_eq_of_modEq A.clock hn (he.sub (Int.ModEq.refl A.lag))
          simp only [base, c, ht, data_unmarked A hη]
          rw [← hEq, sub_sub]
          exact hClock
      have hCong : A.adjustedAnchor f v q - k + offset + c - A.lag ≡
          A.adjustedAnchor f v q - k + P.offset i + c - A.lag [ZMOD n] :=
        (((Int.ModEq.refl (A.adjustedAnchor f v q - k)).add hClockOff).add (Int.ModEq.refl c)).sub
          (Int.ModEq.refl A.lag)
      rw [← clock_eq_of_modEq A.clock hn hCong]
      simpa only [show A.adjustedAnchor f v q - k + offset = A.adjustedAnchor f v q - base by
        dsimp only [base]; omega] using hBad

theorem standard_join_reason (B : A.Bounds) (S : StandardHead A f v s)
    (hSkip : SkippedAt A f s)
    (hCut : k = s + offset) (hCenter : A.center s ≤ k) (hPrefix : AgreesOn f v (A.center s) k)
    (hq : MarkerSearch.FirstAfter {x | f x ≠ v x} (A.center s) q) (hLegal : legal v k)
    {J : Finset ι} {P : Positions ι} {i : ι} (hi : i ∈ J)
    {M₀ : ℕ} {D D₀ K n : ℤ}
    (hSize : 100 * (M₀ : ℤ) ≤ 66 * A.scale.restartLength)
    (hWindow : 100 * offset < 30 * A.scale.restartLength)
    (hWidths : 2100 * A.scale.width ≤ 4 * A.scale.restartLength)
    (hKnown : |A.adjustedAnchor f v q - q| ≤ K ∧ q ≤ A.adjustedAnchor f v q)
    (hGood : ∀ z, 0 ≤ z → z ≤ (M₀ : ℤ) + K →
      A.clock (z + offset - A.lag) ∉ A.badClock)
    (hSep : ¬ CloseMod A.scale.stride (D₀ + M₀) offset)
    (hn : A.clock n = 0)
    (hNorm : ∀ z, n ∣ A.normalize v z - z)
    (hNormMod : ∀ z, A.scale.modulus ∣ A.normalize v z - z)
    (hN : A.scale.width ∣ A.scale.restartLength) (hEll : A.scale.stride ∣ A.scale.width)
    (hStride : A.scale.stride ≡ 1 [ZMOD A.scale.modulus])
    (hD₀ : A.span + A.normalizationBound ≤ D₀)
    (hD : A.span + 2 * A.normalizationBound ≤ D)
    (hClockOff : offset ≡ P.offset i [ZMOD n]) :
    k + (M₀ : ℤ) ≤ q ∧ (offset ≡ P.offset i [ZMOD A.scale.width] → VetoReason A J P D f v k q) := by
  have hS : Sender A f v legal (∅ : Set ℤ) 0 s offset none false := by
    refine ⟨S.no_marker, S.good, S.seed, S.no_contact, by simp, by simp, ?_, ?_, by simp⟩
    · simpa only [data_plain, S.normalized, ← hCut] using hPrefix
    · simpa only [data_plain, S.normalized, ← hCut] using hLegal
  apply matched_join_reason B hS hSkip (by simpa only [data_plain, S.normalized] using hCut)
    hCenter hq hi hSize (by simp only [data_plain, sub_self]; exact (B.width_pos A).le)
    hWindow hWidths hKnown (by simpa only [data_plain, add_zero] using hGood)
    hSep hn hNorm hNormMod hN hEll hStride (baseBound := 0) (H := 0)
  · simp only [data_plain, sub_self]
    exact ⟨0, by simp⟩
  · simpa only [add_zero] using hD₀
  · simp
  · simpa only [add_zero] using hD
  · exact le_rfl
  · simp
  · exact .inl rfl
  · exact .inl ⟨rfl, rfl⟩
  · exact hClockOff
end StarHeight.DeepFromDeep
