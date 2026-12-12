module

public import StarHeight.EpisodeTerminal

@[expose] public section

namespace StarHeight.DeepHead

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeTerminal

variable {α V : Type*} [AddCommGroup V]

inductive Row where
  | plain
  | unmarked
  | marked
  deriving DecidableEq

/-- The head-dependent fields used in the deep position and rounding tests. -/
structure BaseData where
  row : Row
  base : ℤ
  clockCorrection : ℤ
  roundShift : ℤ
  roundResidue : ℤ
  deriving DecidableEq

variable (A : Parameters α V)

/-- The sending origin and its possible family-one contact determine the base
before the sender sees the eventual disagreement. -/
noncomputable def data (f v : ℤ → α) (s : ℤ) (contact : Option ℤ) : BaseData :=
  match contact with
  | none => ⟨.plain, A.normalize v s, 0, 0, 0⟩
  | some h => match A.η f h with
    | none => ⟨.unmarked, A.normalize v h, h - s, h - s, 0⟩
    | some m => ⟨.marked, (A.marked f h m).base, 0, h - s, (m - h) % A.scale.modulus⟩

/-- Which base the terminal restart rule must receive from the family-one lookup. -/
noncomputable def contactBase (f v : ℤ → α) (s : ℤ) (contact : Option ℤ) : Option ℤ :=
  contact.map (fun h => (data A f v s (some h)).base)

@[simp] theorem data_plain (f v : ℤ → α) (s : ℤ) :
    data A f v s none = ⟨.plain, A.normalize v s, 0, 0, 0⟩ := rfl

theorem data_unmarked {f v : ℤ → α} {s h : ℤ} (hη : A.η f h = none) :
    data A f v s (some h) = ⟨.unmarked, A.normalize v h, h - s, h - s, 0⟩ := by simp [data, hη]

theorem data_marked {f v : ℤ → α} {s h m : ℤ} (hη : A.η f h = some m) :
    data A f v s (some h) =
      ⟨.marked, (A.marked f h m).base, 0, h - s, (m - h) % A.scale.modulus⟩ := by
  simp [data, hη]

theorem data_base_eq_terminal (f v : ℤ → α) (s : ℤ) (contact : Option ℤ)
    (hHead : ¬ A.headFault f s) (hContact : A.contactBase f s = contactBase A f v s contact) :
    (A.restart f s v (A.normalize v s)).base = (data A f v s contact).base := by
  cases contact <;> simp [Parameters.restart, hHead, hContact, contactBase]

/-- Near phases differ from a standard phase by one of the early offsets'
differences. -/
def Near (v : ℤ → α) (Δ : Set ℤ) (s : ℤ) : Prop :=
  ∃ d ∈ Δ, A.normalize v (s - d) = s - d

/-- The tests verified on the sending side. They use the original seed and,
in the marked row, require the auxiliary seed to predict the same letters. -/
structure Sender (f v : ℤ → α) (legal : (ℤ → α) → ℤ → Prop)
    (Δ : Set ℤ) (I s P : ℤ) (contact : Option ℤ) (middle : Bool) : Prop where
  no_marker : A.η f s = none
  good_head : ¬ A.headFault f s
  seed : A.seed f (A.center s) = some v
  contact_base : A.contactBase f s = contactBase A f v s contact
  displacement : ∀ h, contact = some h → h - s ∈ Δ
  auxiliary_agrees : ∀ h m, contact = some h → A.η f h = some m →
    A.adjustmentSeed f (m + A.auxiliary) = some v
  continuation : AgreesOn f v (A.center s) ((data A f v s contact).base + P)
  legal_cut : legal v ((data A f v s contact).base + P)
  middle_tests : middle = true → contact = none ∧ Near A v Δ s ∧
    AgreesOn f v (s + I) ((data A f v s contact).base + P)

theorem plain_clock {v : ℤ → α} {n s q : ℤ}
    (hn : n ∣ A.normalize v s - s) :
    q - s ≡ q - A.normalize v s [ZMOD n] := by
  apply Int.modEq_iff_dvd.mpr
  rw [show q - A.normalize v s - (q - s) = -(A.normalize v s - s) by omega]
  exact Int.dvd_neg.mpr hn

theorem contact_clock {v : ℤ → α} {n s h q : ℤ}
    (hn : n ∣ A.normalize v h - h) :
    q - s ≡ q - A.normalize v h + (h - s) [ZMOD n] := by
  apply Int.modEq_iff_dvd.mpr
  rw [show q - A.normalize v h + (h - s) - (q - s) = -(A.normalize v h - h) by omega]
  exact Int.dvd_neg.mpr hn

theorem contact_displacement_bound (H : A.Bounds) {v : ℤ → α} {s h d : ℤ}
    (hsh : |h - s| ≤ d) : |A.normalize v h - A.normalize v s| ≤ d + A.normalizationBound := by
  have hh := H.normalization v h
  have hs := H.normalization v s
  obtain ⟨hlo, hhi⟩ := abs_le.mp hsh
  exact abs_le.mpr ⟨by omega, by omega⟩

theorem marked_base_bounds (H : A.Bounds) {f : ℤ → α} {h m : ℤ} :
    h - 3 * A.scale.width - A.normalizationBound ≤ (A.marked f h m).base ∧
      (A.marked f h m).base < h - 2 * A.scale.width := by
  let initial := A.scale.markedBase h m
  have hπ := H.width_pos
  have hlo : 0 ≤ A.scale.roundState (m - h) := Int.emod_nonneg _ hπ.ne'
  have hhi : A.scale.roundState (m - h) < A.scale.width := Int.emod_lt_of_pos _ hπ
  have h₁ : h - 3 * A.scale.width ≤ initial := by dsimp [initial, EpisodeEndpoint.Scale.markedBase]; omega
  have h₂ : initial < h - 2 * A.scale.width := by dsimp [initial, EpisodeEndpoint.Scale.markedBase]; omega
  change h - 3 * A.scale.width - A.normalizationBound ≤
    ((A.adjustmentSeed f (m + A.auxiliary)).map (fun v => A.normalize v initial)).getD initial ∧
    ((A.adjustmentSeed f (m + A.auxiliary)).map (fun v => A.normalize v initial)).getD initial <
      h - 2 * A.scale.width
  cases hseed : A.adjustmentSeed f (m + A.auxiliary) with
  | none => simpa only [Option.map_none, Option.getD_none] using
      And.intro ((by have := H.bound_nonneg; omega :
        h - 3 * A.scale.width - A.normalizationBound ≤ h - 3 * A.scale.width).trans h₁) h₂
  | some v =>
    have hv := H.normalization v initial
    simp only [Option.map_some, Option.getD_some]
    exact ⟨by omega, by omega⟩

theorem marked_base_eq_of_auxiliary {f v : ℤ → α} {h m : ℤ}
    (hseed : A.adjustmentSeed f (m + A.auxiliary) = some v) :
    (A.marked f h m).base = A.normalize v (A.scale.markedBase h m) := by
  simp [Parameters.marked, hseed]

theorem marked_base_rounding {f v : ℤ → α} {h m : ℤ}
    (hseed : A.adjustmentSeed f (m + A.auxiliary) = some v) :
    let α₀ := A.normalize v (A.scale.markedBase h m) - A.scale.markedBase h m
    (A.marked f h m).base - h ≡
      m - h - ((m - h) % A.scale.modulus) * A.scale.stride + α₀ [ZMOD A.scale.width] := by
  rw [marked_base_eq_of_auxiliary A hseed]
  dsimp only
  let z := m - h - ((m - h) % A.scale.modulus) * A.scale.stride
  have hmod := Int.emod_add_mul_ediv z A.scale.width
  apply Int.modEq_iff_dvd.mpr
  refine ⟨z / A.scale.width + 3, ?_⟩
  change z + (A.normalize v (A.scale.markedBase h m) - A.scale.markedBase h m) -
    (A.normalize v (A.scale.markedBase h m) - h) = _
  unfold EpisodeEndpoint.Scale.markedBase EpisodeEndpoint.Scale.roundState
  change z + (A.normalize v (A.scale.markedBase h m) -
    (h - 3 * A.scale.width + z % A.scale.width)) -
    (A.normalize v (A.scale.markedBase h m) - h) = _
  rw [mul_add]
  omega

/-- One wrap bit recovers the signed difference of two preliminary
normalizations from its residue in the normalization period. -/
theorem normalization_difference_bit {P x y U : ℤ} (_hP : 0 < P)
    (hx₀ : -U - P < x) (hx₁ : x ≤ -U) (hy₀ : -U - P < y) (hy₁ : y ≤ -U) :
    y - x = (y - x) % P - (if y < x then P else 0) := by
  by_cases h : y < x
  · have hr : 0 ≤ y - x + P ∧ y - x + P < P := by omega
    rw [ite_eq_left h, ← Int.add_emod_right (y - x) P, Int.emod_eq_of_lt hr.1 hr.2]
    omega
  · rw [ite_eq_right h, Int.emod_eq_of_lt (by omega : 0 ≤ y - x) (by omega)]
    omega

/-- The provisional displacement of a standard phase is independent of
which such phase is being normalized. -/
theorem same_standard_displacement {P x y U : ℤ} (hP : 0 < P)
    (hx₀ : -U - P < x) (hx₁ : x ≤ -U) (hy₀ : -U - P < y) (hy₁ : y ≤ -U)
    (hx : P ∣ x) (hy : P ∣ y) : x = y := by
  have he := Int.emod_eq_zero_of_dvd (dvd_sub hy hx)
  have hdiff := normalization_difference_bit hP hx₀ hx₁ hy₀ hy₁
  rw [he] at hdiff
  split at hdiff <;> omega

/-- The local computation of the advanced residue used in family-two selection. -/
theorem advanced_distance {s d α α' v q : ℤ} (hv : v = s + α) :
    q - (s + d + α') = (q - v) - d - (α' - α) := by rw [hv]; ring

end StarHeight.DeepHead
