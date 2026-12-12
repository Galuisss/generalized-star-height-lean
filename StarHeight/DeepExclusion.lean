module

public import StarHeight.DeepRounding

@[expose] public section

namespace StarHeight.DeepExclusion

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeDeep EpisodeEndpoint EpisodeTerminal EpisodeTerminal.Parameters
open DeepRounding DeepFilter

variable {α V ι : Type*} [AddCommGroup V]
variable {A : Parameters α V} {f v : ℤ → α} {k q : ℤ}

/-- The small-period branch of the early receiving tests. -/
inductive EarlySmall (A : Parameters α V) {ι : Type*} (J : Finset ι) (P : Positions ι)
    (f : ℤ → α) (k e : ℤ) (d M0 : ℕ) (D : ℤ) : Prop where
  | noSmall (absent : ∀ u, ¬ ShortContinuation d M0 f k u) : EarlySmall A J P f k e d M0 D
  | small (u : ℤ → α) (q : ℤ)
      (seed : ShortContinuation d M0 f k u)
      (first : MarkerSearch.FirstAfter {x | f x ≠ u x} k q)
      (short : 100 * (q - k) < 66 * A.scale.restartLength)
      (adjustment : q + A.adjustLength ≤ e)
      (clockGood : ∀ i ∈ J, ∀ c : ℤ, c = 0 ∨ c = P.clockCorrection i →
        A.clock (A.adjustedAnchor f u q - k + P.offset i + c - A.lag) ∉ A.badClock)
      (roundGood : ∀ i ∈ J, ∀ a b : ℤ,
        (a = 0 ∧ b = 0) ∨ (a = P.roundShift i ∧ b = P.roundResidue i) →
        ¬ Fine A.scale D (q - k + P.offset i) a b) :
      EarlySmall A J P f k e d M0 D

/-- The conjunction defining rejection on a large legal phase and the
additional small-period tests on the early receiver. -/
def EarlyAccept (A : Parameters α V) (J : Finset ι) (P : Positions ι)
    (oneSided : (ℤ → α) → ℤ → Prop) (f : ℤ → α) (k e : ℤ) (d M0 : ℕ) (D : ℤ) : Prop :=
  ¬ oneSided f k ∧ EarlySmall A J P f k e d M0 D

theorem early_large_rejected {J : Finset ι} {P : Positions ι} {oneSided : (ℤ → α) → ℤ → Prop}
    {e D : ℤ} {d M0 : ℕ} (h : oneSided f k) : ¬ EarlyAccept A J P oneSided f k e d M0 D :=
  fun h' => h'.1 h

/-- If the true continuation is small, the early receiver must use that
same continuation and the same first disagreement in all veto checks. -/
theorem early_small_rejected {J : Finset ι} {P : Positions ι} {e D : ℤ} {d M0 : ℕ}
    (hLen : d ^ 2 ≤ M0) (hSmall : ShortContinuation d M0 f k v)
    (hq : MarkerSearch.FirstAfter {x | f x ≠ v x} k q)
    (hReason : 66 * A.scale.restartLength ≤ 100 * (q - k) ∨
      (∃ i ∈ J, ∃ c, (c = 0 ∨ c = P.clockCorrection i) ∧
        A.clock (A.adjustedAnchor f v q - k + P.offset i + c - A.lag) ∈ A.badClock) ∨
      (∃ i ∈ J, ∃ a b, ((a = 0 ∧ b = 0) ∨ (a = P.roundShift i ∧ b = P.roundResidue i)) ∧
        Fine A.scale D (q - k + P.offset i) a b)) :
    ¬ EarlySmall A J P f k e d M0 D := by
  intro h
  cases h with
  | noSmall absent => exact absent v hSmall
  | small u q' seed first hShort _ clockGood roundGood =>
    have hvu := short_continuations_equal hSmall seed (by simp; exact_mod_cast hLen)
    subst u
    have he := MarkerSearch.firstAfter_unique hq first
    subst q'
    rcases hReason with hLong | ⟨i, hi, c, hc, hBad⟩ | ⟨i, hi, a, b, hab, hf⟩
    · omega
    · exact clockGood i hi c hc hBad
    · exact roundGood i hi a b hab hf

theorem early_small_rejected_at_end {J : Finset ι} {P : Positions ι} {e D : ℤ} {d M0 : ℕ}
    (hLen : d ^ 2 ≤ M0) (hSmall : ShortContinuation d M0 f k v)
    (hp : AgreesOn f v k e) (hPos : 0 < A.adjustLength) :
    ¬ EarlySmall A J P f k e d M0 D := by
  intro h
  cases h with
  | noSmall absent => exact absent v hSmall
  | small u q seed first _ hAvail _ _ =>
    have hvu := short_continuations_equal hSmall seed (by simp; exact_mod_cast hLen)
    subst u
    exact first.1 (hp q first.2.1 (by omega))

/-- An early position displaced from its normalized origin by a small multiple
of the clock period always triggers the deep receiver's early veto whenever
a true grid, endpoint, or clock test fires. -/
theorem deep_veto_from_early {C : Scales} {φ : ℤ →+ V} {W : Set V}
    {P : Finset ℤ} {p base k anchor U D₀ n : ℤ} {O : Observation}
    (hp : p ∈ P) (ha : anchor ∈ O.anchors) (hShift : |k - p - base| ≤ U)
    (hG : U ≤ C.G) (hD : D₀ + U ≤ C.tolerance)
    (hn : φ n = 0) (hDiv : n ∣ k - p - base)
    (hReason : CloseMod C.N C.G (O.position - base) ∨
      CloseMod C.ell D₀ (O.position - base) ∨ φ (anchor - base - C.lag) ∈ W) :
    EarlyVeto C φ W P k O := by
  refine ⟨p, hp, anchor, ha, ?_⟩
  rcases hReason with hNear | hRound | hBad
  · left
    have h := hNear.sub (show CloseMod C.N U (k - p - base) from ⟨0, by simpa using hShift⟩)
    rw [show O.position - base - (k - p - base) = O.position - k + p by ring] at h
    exact h.mono (by omega)
  · right; left
    have h := hRound.sub (show CloseMod C.ell U (k - p - base) from ⟨0, by simpa using hShift⟩)
    rw [show O.position - base - (k - p - base) = O.position - k + p by ring] at h
    exact h.mono hD
  · right; right
    refine ⟨0, by simp, ?_⟩
    obtain ⟨j, hj⟩ := hDiv
    have he : anchor - k + p + 0 - C.lag = anchor - base - C.lag - j • n := by
      change anchor - k + p + 0 - C.lag = anchor - base - C.lag - j * n
      rw [mul_comm j n, ← hj]
      ring
    rwa [he, map_sub, map_zsmul, hn, zsmul_zero, sub_zero]

end StarHeight.DeepExclusion
