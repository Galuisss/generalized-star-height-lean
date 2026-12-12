module

public import StarHeight.ParamsAdjust
public import StarHeight.ParamsMarkers

/-! Finite legal rotations and adjustments indexed by ordered template pairs. -/

@[expose] public section

open scoped BigOperators Classical
open OAI.GeneralizedStarHeight

namespace StarHeight.Params

variable {α : Type*} [Fintype α] {d d₀ Be : ℕ}

structure TemplatePhases (α : Type*) (d d₀ Be : ℕ) where
  standard : ∀ c : Template α d, StandardPhase c.period Be
  trial : Template α d → ℤ
  legal : Template α d → Finset ℤ
  legal_card : ∀ c, (legal c).card ≤ max d₀ Be
  standard_iff : ∀ c x, (standard c).isStandard x ↔
    ∃ y ∈ legal c, x + trial c ≡ y [ZMOD (c.period : ℤ)]

namespace TemplatePhases

variable (P : TemplatePhases α d d₀ Be)

noncomputable def rotations (c : Template α d) : Finset (ShortStream α d) :=
  (P.legal c).image c.representative.shift

omit [Fintype α] in
theorem rotations_card (c : Template α d) : (P.rotations c).card ≤ max d₀ Be :=
  Finset.card_image_le.trans (P.legal_card c)

noncomputable def normalization (n : ℕ) (U : ℤ) (hn : 0 < n) (hBe : 0 < Be)
    (hU : 0 ≤ U) (hcop : ∀ c : Template α d, n.Coprime c.period) : Normalization α d :=
  ⟨n, Be, U, hn, hBe, hU, hcop, P.standard⟩

end TemplatePhases

private theorem standard_all_phases_large {p Be copies trials : ℕ} {h₀ : ℤ}
    {M : PhaseOffsets Be copies trials h₀} {early : Finset ℤ} {center : ℤ} {fault : ℤ → Prop}
    (L : LargePhases p Be copies trials M early center fault) (hp : 0 < p) (x : ℤ) :
    (L.standard hp).isStandard x ↔ ∃ θ : Fin (Nat.gcd p Be), x ≡ L.phase θ [ZMOD (p : ℤ)] := by
  constructor
  · intro h
    rcases h with h | h
    · cases h
    · exact ⟨_, h⟩
  · rintro ⟨θ, hθ⟩
    right
    have hgd : (p.gcd Be : ℤ) ∣ (p : ℤ) := by exact_mod_cast Nat.gcd_dvd_left p Be
    have he := hθ.of_dvd hgd
    have e := he.trans (L.compatible θ)
    have e' : LargePhases.residueIndex (Nat.gcd_pos_of_pos_left Be hp) x = θ := by
      apply Fin.ext
      have hlt : (θ.val : ℤ) < (p.gcd Be : ℤ) := by exact_mod_cast θ.isLt
      have hθr := Int.emod_eq_of_lt (show 0 ≤ (θ.val : ℤ) by positivity) hlt
      change x % (p.gcd Be : ℤ) = (θ.val : ℤ) % (p.gcd Be : ℤ) at e
      simpa [LargePhases.residueIndex] using congrArg Int.toNat (e.trans hθr)
    change x ≡ L.phase (LargePhases.residueIndex (Nat.gcd_pos_of_pos_left Be hp) x) [ZMOD (p : ℤ)]
    rwa [e']

/-- Make the phase choices simultaneously for all short-period templates. -/
theorem exists_templatePhases {copies trials K : ℕ} {h₀ : ℤ}
    (M : PhaseOffsets Be copies trials h₀) (early : Finset ℤ)
    (hd₀ : 2 ≤ d₀) (hK : d₀ ^ 2 + 1 ≤ K) (hBe : 0 < Be)
    (htrials : early.card * (Be * copies) ^ 2 < trials)
    {budget : ℕ} (hcopies : (early.card ^ 4 + early.card ^ 3) * budget < copies)
    (htrialBound : ∀ i, M.trial i < (d₀ : ℤ))
    (hfault : (ℤ → α) → ℤ → Prop)
    (hbudget : ∀ (c : Template α d) (center : ℤ) (j : Fin Be) (s : ℤ),
      ((Finset.univ : Finset (Fin copies)).filter (fun i =>
        hfault c.representative.val (center - M.offset (j, i) + s))).card ≤ budget)
    (hh : 0 ≤ h₀) :
    ∃ P : TemplatePhases α d d₀ Be,
      (∀ c, d₀ ≤ c.period → ∀ θ ∈ P.legal c, ∃ j i,
        θ + M.testOffset (j, i) ∈ oneSidedMarkers d₀ K c.representative.val) ∧
      (∀ c, d₀ ≤ c.period → ∀ θ ∈ P.legal c, ∀ a ∈ early,
        ¬ (P.standard c).isStandard (θ - a)) ∧
      (∀ c, d₀ ≤ c.period → ∀ θ ∈ P.legal c, ∀ s ∈ PhaseChecks early (P.trial c),
        ¬ hfault c.representative.val (θ - P.trial c + s)) ∧
      ∀ c, c.period < d₀ → P.trial c = 0 ∧ (P.standard c).all = true := by
  have hSmall (c : Template α d) :
      ∃ S : StandardPhase c.period Be, ∃ F : Finset ℤ,
        S.all = true ∧ F.card ≤ c.period ∧
        ∀ x, S.isStandard x ↔ ∃ y ∈ F, x ≡ y [ZMOD (c.period : ℤ)] := by
    let S : StandardPhase c.period Be :=
      ⟨true, fun x => x % (c.period.gcd Be : ℤ), fun x => Int.emod_emod _ _,
        fun he => he⟩
    let F := (Finset.range c.period).image (fun i : ℕ => (i : ℤ))
    refine ⟨S, F, rfl, Finset.card_image_le.trans (by simp), ?_⟩
    intro x
    constructor
    · intro _
      let y := x % (c.period : ℤ)
      have hp : (0 : ℤ) < c.period := by exact_mod_cast c.period_pos
      have hz : 0 ≤ y := Int.emod_nonneg _ hp.ne'
      have ht : y < (c.period : ℤ) := Int.emod_lt_of_pos _ hp
      exact ⟨y, Finset.mem_image.mpr ⟨y.toNat, Finset.mem_range.mpr (by omega),
        Int.toNat_of_nonneg hz⟩, (Int.emod_emod _ _).symm⟩
    · intro _
      exact Or.inl rfl
  have hLarge (c : Template α d) (hc : d₀ ≤ c.period) :
      ∃ center, center ∈ oneSidedMarkers d₀ K c.representative.val ∧
        Nonempty (LargePhases c.period Be copies trials M early center (hfault c.representative.val)) := by
    obtain ⟨x, hx⟩ := large_template_hits hd₀ hK c hc
    refine ⟨x, hx, exists_largePhases M early x _ c.period_pos hBe budget htrials hcopies ?_ (hbudget c x) hh⟩
    intro i
    exact (htrialBound i).trans_le (by exact_mod_cast hc)
  have H (c : Template α d) :
      ∃ (S : StandardPhase c.period Be) (r : ℤ) (F : Finset ℤ),
        F.card ≤ max d₀ Be ∧ (∀ x, S.isStandard x ↔ ∃ y ∈ F, x + r ≡ y [ZMOD (c.period : ℤ)]) ∧
        (d₀ ≤ c.period → ∀ θ ∈ F, ∃ j i, θ + M.testOffset (j, i) ∈ oneSidedMarkers d₀ K c.representative.val) ∧
        (d₀ ≤ c.period → ∀ θ ∈ F, ∀ a ∈ early, ¬ S.isStandard (θ - a)) ∧
        (d₀ ≤ c.period → ∀ θ ∈ F, ∀ s ∈ PhaseChecks early r, ¬ hfault c.representative.val (θ - r + s)) ∧
        (c.period < d₀ → r = 0 ∧ S.all = true) := by
    by_cases hc : c.period < d₀
    · obtain ⟨S, F, hS, hcard, h⟩ := hSmall c
      exact ⟨S, 0, F, hcard.trans (hc.le.trans (le_max_left _ _)), by simpa using h,
        fun e => (not_le_of_gt hc e).elim, fun e => (not_le_of_gt hc e).elim,
        fun e => (not_le_of_gt hc e).elim, fun _ => ⟨rfl, hS⟩⟩
    · obtain ⟨x, hx, ⟨L⟩⟩ := hLarge c (le_of_not_gt hc)
      let F := (Finset.univ : Finset (Fin (Nat.gcd c.period Be))).image (fun i => L.phase i + L.shift)
      have hcard : F.card ≤ max d₀ Be :=
        Finset.card_image_le.trans (by
          simpa using (Nat.gcd_le_right c.period hBe).trans (le_max_right d₀ Be))
      refine ⟨L.standard c.period_pos, L.shift, F, hcard, ?_, ?_, ?_, ?_, fun h => (hc h).elim⟩
      · intro z
        rw [standard_all_phases_large]
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨_, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi.add_right L.shift⟩
        · rintro ⟨y, hy, he⟩
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
          exact ⟨i, Int.ModEq.add_right_cancel' L.shift he⟩
      · intro _ θ hθ
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hθ
        exact ⟨L.menu j, L.trial, by simpa only [PhaseOffsets.testOffset, L.rejected_at] using hx⟩
      · intro _ θ hθ a ha h
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hθ
        obtain ⟨q, hq⟩ := (standard_all_phases_large L c.period_pos _).mp h
        exact L.early_not_standard j q ha hq
      · intro _ θ hθ s hs
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hθ
        rw [add_sub_cancel_right]
        exact L.safe j s hs
  choose S r F hcard hStd hReject hNot hSafe hShort using H
  exact ⟨⟨S, r, F, hcard, hStd⟩, hReject, hNot, hSafe, hShort⟩

namespace ShortStream

omit [Fintype α] in
theorem exists_disagreement (v w : ShortStream α d) (h : v ≠ w) :
    ∃ q : ℕ, q < d ^ 2 ∧ v.val q ≠ w.val q := by
  by_contra hn
  push Not at hn
  apply h
  apply Subtype.ext
  apply DeepCross.short_agreement v.property w.property (r := d ^ 2) (k := 0) le_rfl
  intro x hx hx'
  have hcast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx
  have hlt : x.toNat < d ^ 2 := by omega
  simpa only [hcast] using hn x.toNat hlt

omit [Fintype α] in
theorem exists_any_disagreement (v w : ShortStream α d) (h : v ≠ w) :
    ∃ q : ℕ, v.val q ≠ w.val q := by
  obtain ⟨q, _, he⟩ := v.exists_disagreement w h
  exact ⟨q, he⟩

noncomputable def commonPrefix (v w : ShortStream α d) : ℕ :=
  if h : v = w then 0 else Nat.find (v.exists_any_disagreement w h)

omit [Fintype α] in
theorem commonPrefix_spec (v w : ShortStream α d) (h : v ≠ w) :
    v.val (v.commonPrefix w) ≠ w.val (v.commonPrefix w) ∧
      ∀ r < v.commonPrefix w, v.val r = w.val r := by
  unfold commonPrefix
  rw [dite_eq_right h]
  exact ⟨Nat.find_spec (v.exists_any_disagreement w h),
    fun r hr => not_not.mp (Nat.find_min (v.exists_any_disagreement w h) hr)⟩

omit [Fintype α] in
theorem commonPrefix_lt (v w : ShortStream α d) (h : v ≠ w) : v.commonPrefix w < d ^ 2 := by
  obtain ⟨q, hq, he⟩ := v.exists_disagreement w h
  rw [commonPrefix, dite_eq_right h]
  exact (Nat.find_min' _ he).trans_lt hq

end ShortStream

namespace TemplatePhases

variable (P : TemplatePhases α d d₀ Be)

noncomputable def disagreementLengths (c c' : Template α d) : Finset ℤ :=
  ((P.rotations c ×ˢ P.rotations c').filter (fun p => p.1 ≠ p.2)).image
    (fun p => (p.1.commonPrefix p.2 : ℤ))

omit [Fintype α] in
theorem disagreementLengths_card (c c' : Template α d) :
    (P.disagreementLengths c c').card ≤ max d₀ Be ^ 2 := by
  unfold disagreementLengths
  apply Finset.card_image_le.trans
  apply (Finset.card_filter_le _ _).trans
  rw [Finset.card_product, pow_two]
  exact Nat.mul_le_mul (P.rotations_card c) (P.rotations_card c')

omit [Fintype α] in
theorem commonPrefix_mem {c c' : Template α d} {v w : ShortStream α d}
    (hv : v ∈ P.rotations c) (hw : w ∈ P.rotations c') (he : v ≠ w) :
    (v.commonPrefix w : ℤ) ∈ P.disagreementLengths c c' :=
  Finset.mem_image.mpr ⟨(v, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hw⟩, he⟩, rfl⟩

noncomputable def adjustmentFn (delta : Template α d → Template α d → ℤ)
    (v w : ℤ → α) : ℤ :=
  if hv : DeepCross.ShortPeriod d v then
    if hw : DeepCross.ShortPeriod d w then delta (ShortStream.template ⟨v,hv⟩) (ShortStream.template ⟨w,hw⟩)
    else 0
  else 0

omit [Fintype α] in
theorem adjustmentFn_translate (delta : Template α d → Template α d → ℤ) (v w : ℤ → α) (a b : ℤ) :
    adjustmentFn delta (shiftStream v a) (shiftStream w b) = adjustmentFn delta v w := by
  by_cases hv : DeepCross.ShortPeriod d v <;> by_cases hw : DeepCross.ShortPeriod d w
  · let v' : ShortStream α d := ⟨v, hv⟩
    let w' : ShortStream α d := ⟨w, hw⟩
    simp only [adjustmentFn, dite_eq_left hv, dite_eq_left hw,
      dite_eq_left ((shortPeriod_shiftStream v a).mpr hv),
      dite_eq_left ((shortPeriod_shiftStream w b).mpr hw)]
    change delta (v'.shift a).template (w'.shift b).template = delta v'.template w'.template
    simp only [ShortStream.template_shift]
  · simp [adjustmentFn, hv, hw, shortPeriod_shiftStream]
  · simp [adjustmentFn, hv, shortPeriod_shiftStream]
  · simp [adjustmentFn, hv, shortPeriod_shiftStream]

omit [Fintype α] in
/-- A single adjustment per ordered template pair works at every disagreement of
its legal rotations, including distinct rotations of the same template. -/
theorem exists_adjustments {I V : Type*} [AddCommGroup V]
    (P₀ A : Finset ℤ) (clock : ℤ →+ V) (W : Set V) (t ε : I → ℤ)
    (K clockBudget : ℕ) (D : ℤ) (hD : 0 ≤ D)
    (hε : ∀ i, |ε i| ≤ D)
    (hsep : ∀ i j, i ≠ j → 2 * (D + K) < |t i - t j|)
    (hK : max d₀ Be ^ 2 * ((P₀.card + 2) * clockBudget) < K + 1)
    (hP : ∀ p ∈ P₀, ∀ b : Fin (K + 1), p + (b.val : ℤ) ∈ A)
    (ht : ∀ i, ∀ b : Fin (K + 1), t i + (b.val : ℤ) ∈ A ∧
      t i + ε i + (b.val : ℤ) ∈ A)
    (hclock : ∀ lag, (A.filter (fun u => clock (lag + u) ∈ W)).card ≤ clockBudget) :
    ∃ delta : Template α d → Template α d → ℤ,
      (∀ c c', 0 ≤ delta c c' ∧ delta c c' ≤ K) ∧
      ∀ c c' lag, lag ∈ P.disagreementLengths c c' →
        (∀ p ∈ P₀, clock (lag + (p + delta c c')) ∉ W) ∧
        ∀ i, clock (lag + (t i + delta c c')) ∉ W ∧
          clock (lag + (t i + ε i + delta c c')) ∉ W := by
  have hex (c c' : Template α d) :=
    exists_safe_adjustment P₀ (P.disagreementLengths c c') A clock W t ε K clockBudget D hD hε hsep
      ((Nat.mul_le_mul_right _ (P.disagreementLengths_card c c')).trans_lt hK) hP ht
      (fun lag _ => hclock lag)
  choose delta h using hex
  refine ⟨fun c c' => (delta c c').val, ?_,h⟩
  intro c c'
  change 0 ≤ ((delta c c').val : ℤ) ∧ ((delta c c').val : ℤ) ≤ (K : ℤ)
  exact ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ (delta c c').isLt⟩

end TemplatePhases

end StarHeight.Params
