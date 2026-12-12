module

public import StarHeight.DeepPhysicalSeparation

@[expose] public section

namespace StarHeight.DeepPhysicalSeparation

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeDeep EpisodeTerminal EpisodeTerminal.Parameters DeepExclusion DeepHead DeepFilter
open DeepStop DeepTracking DeepCross DeepFromDeep

variable {α V ι : Type*} [AddCommGroup V]
variable {A : Parameters α V} {f v : ℤ → α} {s k l e q origin : ℤ}
variable {offset G I : ℤ} {Δ : Set ℤ} {contact : Option ℤ} {mid : Bool}
variable {legal : (ℤ → α) → ℤ → Prop}
variable {J : Finset ι} {T : Positions ι} {i : ι} {M₀ : ℕ} {D : ℤ}

/-- The width, spacing and clock inequalities for the early-veto tests. -/
structure VetoPlan (A : Parameters α V) (f v : ℤ → α) (s offset : ℤ) (contact : Option ℤ)
    (J : Finset ι) (T : Positions ι) (i : ι) (M₀ : ℕ) (D : ℤ) where
  rough : ℤ
  markerSpan : ℤ
  adjustmentMax : ℤ
  clockPeriod : ℤ
  baseVariation : ℤ
  index : i ∈ J
  size : 100 * (M₀ : ℤ) ≤ 66 * A.scale.restartLength
  window : 100 * offset < 30 * A.scale.restartLength
  widths : 2100 * A.scale.width ≤ 4 * A.scale.restartLength
  anchor : ∀ q, |A.adjustedAnchor f v q - q| ≤ adjustmentMax ∧ q ≤ A.adjustedAnchor f v q
  clock : ∀ z, 0 ≤ z → z ≤ (M₀ : ℤ) + adjustmentMax →
    ∀ c, c = 0 ∨ c = (data A f v s contact).clockCorrection →
      A.clock (z + offset + c - A.lag) ∉ A.badClock
  separates : ¬ CloseMod A.scale.stride (rough + M₀) offset
  clock_kernel : A.clock clockPeriod = 0
  norm_clock : ∀ z, clockPeriod ∣ A.normalize v z - z
  norm_modulus : ∀ z, A.scale.modulus ∣ A.normalize v z - z
  block_width : A.scale.width ∣ A.scale.restartLength
  width_stride : A.scale.stride ∣ A.scale.width
  stride_modulus : A.scale.stride ≡ 1 [ZMOD A.scale.modulus]
  base_upper : (data A f v s contact).base - A.normalize v s ≤ A.scale.width
  base_rough : CloseMod A.scale.stride baseVariation ((data A f v s contact).base - A.normalize v s)
  rough_room : A.span + A.normalizationBound + baseVariation ≤ rough
  base_nonnegative : 0 ≤ baseVariation
  missing : A.ζ f s = none → ∀ h, contact = some h → A.η f h = none
  fine_room : A.span + 2 * A.normalizationBound + markerSpan ≤ D
  marker_nonnegative : 0 ≤ markerSpan
  marker_room : ∀ h m, contact = some h → A.η f h = some m → |m - h| ≤ markerSpan
  clock_field : (data A f v s contact).clockCorrection = T.clockCorrection i
  shift_field : (data A f v s contact).roundShift = T.roundShift i
  residue_field : (data A f v s contact).roundResidue = T.roundResidue i
  clock_offset : offset ≡ T.offset i [ZMOD clockPeriod]

theorem VetoPlan.reason_after_padding (B : A.Bounds)
    (V : VetoPlan A f v s offset contact J T i M₀ D)
    (S : Sender A f v legal Δ I s offset contact mid)
    (hLong : 11 * A.scale.width < A.scale.restartLength)
    (hStart : Boundaries A f origin s) (hWhole : Boundaries A f origin e)
    (hs : s < e) (hqEnd : q < e) (hk : k = (data A f v s contact).base + offset)
    (hG : 0 ≤ G) (H : MatchPlan A f v s k offset G (data A f v s contact).base legal)
    (j : ℕ) (hL : l = k + (j : ℤ) * A.scale.restartLength)
    (hLegal : legal v l) (hAg : AgreesOn f v (A.center s) l)
    (hq : MarkerSearch.FirstAfter {x | f x ≠ v x} (A.center s) q) :
    l + (M₀ : ℤ) ≤ q ∧ (offset ≡ T.offset i [ZMOD A.scale.width] → VetoReason A J T D f v l q) := by
  by_cases hj : j = 0
  · have hkl : l = k := by simp [hL,hj]
    rw [hkl]
    exact matched_join_reason B S (hWhole.next_skipped B hLong hStart hs) hk H.center hq V.index
      V.size V.base_upper V.window V.widths (V.anchor q) (fun z hz hz' => V.clock z hz hz' _ (.inr rfl))
      V.separates V.clock_kernel V.norm_clock V.norm_modulus V.block_width V.width_stride V.stride_modulus
      V.base_rough V.rough_room V.missing V.fine_room V.marker_nonnegative V.marker_room
      (.inr V.clock_field) (.inr ⟨V.shift_field,V.residue_field⟩) V.clock_offset
  · let t := (data A f v s contact).base + (j : ℤ) * A.scale.restartLength
    have htEq : l = t + offset := by dsimp only [t]; omega
    have hN : 0 < A.scale.restartLength := by have := B.width_pos A; omega
    have hStd := H.standard j (Nat.pos_of_ne_zero hj) (fun z hz hz' =>
      hAg z hz (by change z < t + G at hz'; have := H.offset_room; omega))
    have hReach : Boundaries A f origin t := by
      apply grid_reaches B S hLong hStart j (Nat.pos_of_ne_zero hj)
      · have ho := hG.trans H.offset_room
        exact fun x hx hx' => hAg x hx (by change x < t at hx'; omega)
      · intro m hm hm'
        apply H.standard m hm
        have hMul := mul_le_mul_of_nonneg_right (show (m : ℤ) ≤ j by omega) hN.le
        have hOff := H.offset_room
        intro x hx hx'
        apply hAg x hx
        dsimp only [t] at *
        omega
    have hsT : s ≤ t := by
      have hπ := B.width_pos A
      have hb := (sender_base_range B S).1
      have hMul : A.scale.restartLength ≤ (j : ℤ) * A.scale.restartLength := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ j by omega) hN.le
      dsimp only [t]
      omega
    have hkQ : l ≤ q := by
      by_contra! h
      exact hq.1 (hAg q hq.2.1 h)
    have hBefore : t < e := by have := hG.trans H.offset_room; omega
    have hCenter : A.center t ≤ l := by
      have hh := H.head_room
      unfold Parameters.center at *
      omega
    have hSCenter : A.center s ≤ A.center t := by unfold Parameters.center; omega
    have hQ : MarkerSearch.FirstAfter {x | f x ≠ v x} (A.center t) q :=
      ⟨hq.1, hCenter.trans hkQ, fun x hx hx' => hq.2.2 x hx (hSCenter.trans hx')⟩
    have hA' : A.span + A.normalizationBound ≤ V.rough := by
      have := V.base_nonnegative
      have := V.rough_room
      omega
    have hD' : A.span + 2 * A.normalizationBound ≤ D := by
      have := V.fine_room
      have := V.marker_nonnegative
      omega
    exact standard_join_reason B hStd (hWhole.next_skipped B hLong hReach hBefore) htEq hCenter
      (fun x hx => hAg x (hSCenter.trans hx)) hQ hLegal V.index V.size V.window V.widths
      (V.anchor q) (fun z hz hz' => by simpa only [add_zero] using V.clock z hz hz' 0 (.inl rfl))
      V.separates V.clock_kernel V.norm_clock V.norm_modulus V.block_width V.width_stride
      V.stride_modulus hA' hD' V.clock_offset


/-- The clock and endpoint-spacing bounds also rule out a change of legal
rotation at any physical deep join. -/
theorem VetoPlan.match_plan (B : A.Bounds) (V : VetoPlan A f v s offset contact J T i M₀ D)
    (S : Sender A f v legal Δ I s offset contact mid)
    (hk : k = (data A f v s contact).base + offset)
    (hCenter : A.center s ≤ k) (hHead : A.center s - s ≤ offset) (hG : G ≤ offset)
    (hAdjust : 100 * (A.adjustLength : ℤ) ≤ 66 * A.scale.restartLength)
    (hSep : ¬ CloseMod A.scale.stride (V.rough + A.adjustLength) offset)
    (hStd : ∀ j : ℕ, 0 < j →
      AgreesOn f v (A.center s) ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength + G) →
      StandardHead A f v ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength))
    (hLegalPhase : ∀ j : ℕ, legal v (k + (j : ℤ) * A.scale.restartLength))
    (hClock : ∀ t u z c, ShortPeriod A.searches.d u → legal u t → legal v t →
      (c = 0 ∨ c = (data A f v s contact).clockCorrection) →
      MarkerSearch.FirstAfter {x | v x ≠ u x} t z →
      A.clock (z - t + A.adjustment v u + offset + c - A.lag) ∉ A.badClock) :
    MatchPlan A f v s k offset G (data A f v s contact).base legal := by
  refine ⟨hCenter, hHead, hG, hStd, ?_, ?_⟩
  · intro q u hq hSkip hu hLegal hSee
    refine (DeepJoin.initial_boundary_agrees B S hSkip hu (by simpa only [hk] using hSee)
      (by simpa only [hk] using hCenter) hq V.base_upper V.window V.widths hAdjust
      V.clock_kernel V.norm_clock V.block_width V.width_stride V.base_rough V.rough_room
      V.missing hSep ?_).symm
    exact fun z hz => hClock _ u z _ hu (hk ▸ hLegal) S.legal_cut (.inr rfl) hz
  · intro j q u hj
    let t := (data A f v s contact).base + (j : ℤ) * A.scale.restartLength
    dsimp only
    intro hq hSkip hStandard hu hLegal hAgree hSee
    have hCenter' : A.center t ≤ t + offset := by unfold Parameters.center at *; omega
    have hπ := B.width_pos A
    have hw := V.widths
    have hr := V.rough_room
    have hb := V.base_nonnegative
    refine (DeepJoin.standard_boundary_agrees B hStandard hSkip hu hSee hCenter' hAgree hq
      V.window (by omega) hAdjust V.block_width V.width_stride (by omega) hSep ?_).symm
    intro z hz
    have hv : legal v (t + offset) := by
      have he : t + offset = k + (j : ℤ) * A.scale.restartLength := by dsimp only [t]; rw [hk]; ring
      rw [he]
      exact hLegalPhase j
    have hh := hClock (t + offset) u z 0 hu hLegal hv (.inl rfl) hz
    convert hh using 2
    dsimp only [t]
    ring_nf


open OAI.GeneralizedStarHeight WordIntervals EarlyState DeepLanguage
open scoped Computability

variable {M : Type*} [Monoid M] [Fintype M] {g K r d N : ℕ}
  (P : EarlyPlan.Program α V M g K r d N)
  (E : Tests α V ι (Space M × EarlyPlan.Memory M g K r) (Space M))

/-- The deep-to-early obligation of the joint separation theorem. The
veto is taken at the actual standard origin after each matching block. -/
theorem from_deep_veto (C : E.Covariant) (L : E.Local)
    {one : (ℤ → α) → ℤ → Prop} {preliminary : ℤ}
    (hA : E.terminal = P.E) (hN : E.terminal.scale.restartLength = E.padLength)
    (hG : 0 ≤ E.scales.G) (hFit : 2 * (E.terminal.adjustLength : ℤ) ≤ E.padLength)
    (hCov : ∀ u : ℤ → α, ∀ t, E.legal u t ↔ E.legal (fun i => u (i + t)) 0)
    (hM : d ^ 2 ≤ M₀) (hEnd : P.run.Reach f e)
    (hPlan : ∀ s k j v i, E.SendAt f v s k j i →
      MatchPlan E.terminal f v s k ((E.positions v).offset i) E.scales.G
        (data E.terminal f v s (E.contact f s)).base E.legal)
    (hLegal : ∀ v k, ShortPeriod E.terminal.searches.d v → E.legal v k →
      ∀ n : ℕ, E.legal v (k + (n : ℤ) * E.terminal.scale.restartLength))
    (hClass : ∀ l v, E.legal v l → ShortPeriod d v ∨
      (AgreesOn f v l (l + (M₀ : ℤ)) → one f l))
    (hVeto : ∀ s k j v i, E.SendAt f v s k j i →
      VetoPlan E.terminal f v s ((E.positions v).offset i) (E.contact f s) J T i M₀ D)
    (hFine : ∀ v i, ShortPeriod d v → (E.positions v).offset i ≡ T.offset i [ZMOD E.terminal.scale.width]) :
    ∀ s k l b j y, P.run.Reach f s → s ≤ k → k ≤ l → l ≤ b → b ≤ e →
      piece f s k ∈ E.transmission.send j → piece f k l ∈ E.transmission.padding∗ →
      piece f l b ∈ P.receive (allow E.terminal J T one d M₀ preliminary D) y → False := by
  apply from_deep P E C L hA hN hG hFit hCov hM hEnd hPlan hLegal hClass
  intro s k l j v i n q hs hse hSend hLen hPrefix hq hqe
  have H := hPlan s k j v i hSend
  have S := hSend.2.2.2.1
  have V := hVeto s k j v i hSend
  have hPhase := hLegal v k (E.terminal.seed_spec.mp S.seed).1
    (by rw [hSend.2.1]; exact S.legal_cut) n
  rw [← hLen] at hPhase
  change Boundaries P.E f 0 s at hs
  change Boundaries P.E f 0 e at hEnd
  obtain ⟨hRoom,hReason⟩ := V.reason_after_padding L.bounds S (hA.symm ▸ P.long)
    (hA.symm ▸ hs) (hA.symm ▸ hEnd) hse hqe hSend.2.1 hG H n hLen hPhase hPrefix hq
  exact ⟨hRoom,fun hSmall => hReason (hFine v i hSmall)⟩
end StarHeight.DeepPhysicalSeparation
