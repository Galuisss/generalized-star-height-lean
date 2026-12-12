module

public import StarHeight.ParamsNormalize

/-! Standard and legal rotations chosen from the finite phase menus. -/

@[expose] public section

open OAI.GeneralizedStarHeight
open scoped BigOperators Classical

namespace StarHeight.Params

def PhaseChecks (early : Finset ℤ) (r : ℤ) : Finset ℤ :=
  ((Finset.univ : Finset (↥early × ↥early × ↥early × ↥early)).image
    (fun x => x.1.val - x.2.1.val + (x.2.2.1.val - x.2.2.2.val))) ∪
  ((Finset.univ : Finset (↥early × ↥early × ↥early)).image
    (fun x => r - x.1.val + (x.2.1.val - x.2.2.val)))

theorem PhaseChecks.card_le (early : Finset ℤ) (r : ℤ) :
    (PhaseChecks early r).card ≤ early.card ^ 4 + early.card ^ 3 := by
  unfold PhaseChecks
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add
  · apply Finset.card_image_le.trans
    simp [pow_succ, mul_assoc]
  · apply Finset.card_image_le.trans
    simp [pow_succ, mul_assoc]

structure LargePhases (p Be copies trials : ℕ) {h₀ : ℤ}
    (M : PhaseOffsets Be copies trials h₀) (early : Finset ℤ) (center : ℤ) (fault : ℤ → Prop) where
  trial : Fin trials
  menu : Fin (Nat.gcd p Be) → Fin Be × Fin copies
  compatible : ∀ θ, center - M.offset (menu θ) ≡ (θ.val : ℤ) [ZMOD (Nat.gcd p Be : ℤ)]
  safe : ∀ θ s, s ∈ PhaseChecks early (M.trial trial) → ¬ fault (center - M.offset (menu θ) + s)
  avoids : ∀ a ∈ early, ∀ j k : Fin Be × Fin copies,
    M.trial trial % (p : ℤ) ≠ (a + M.offset j - M.offset k) % (p : ℤ)

namespace LargePhases

variable {p Be copies trials : ℕ} {h₀ : ℤ} {M : PhaseOffsets Be copies trials h₀}
  {early : Finset ℤ} {center : ℤ} {fault : ℤ → Prop}

def phase (C : LargePhases p Be copies trials M early center fault) (θ : Fin (Nat.gcd p Be)) : ℤ :=
  center - M.offset (C.menu θ)

def shift (C : LargePhases p Be copies trials M early center fault) : ℤ := M.trial C.trial

theorem rejected_at (C : LargePhases p Be copies trials M early center fault) (θ : Fin (Nat.gcd p Be)) :
    C.phase θ + C.shift + (M.offset (C.menu θ) - M.trial C.trial) = center := by
  simp only [phase, shift]
  ring

theorem early_not_standard (C : LargePhases p Be copies trials M early center fault)
    (θ θ' : Fin (Nat.gcd p Be)) {a : ℤ} (ha : a ∈ early) :
    ¬ (C.phase θ + C.shift - a ≡ C.phase θ' [ZMOD (p : ℤ)]) := by
  intro he
  apply C.avoids a ha (C.menu θ) (C.menu θ')
  apply Int.modEq_iff_dvd.mpr
  have h := Int.modEq_iff_dvd.mp he
  convert h using 1
  simp only [phase, shift]
  ring

def residueIndex (hg : 0 < Nat.gcd p Be) (phase : ℤ) : Fin (Nat.gcd p Be) :=
  ⟨(phase % (Nat.gcd p Be : ℤ)).toNat, by
    have hg' : (0 : ℤ) < Nat.gcd p Be := by exact_mod_cast hg
    have hn : 0 ≤ phase % (Nat.gcd p Be : ℤ) := Int.emod_nonneg _ hg'.ne'
    have hl := Int.emod_lt_of_pos phase hg'
    omega⟩

def standard (C : LargePhases p Be copies trials M early center fault) (hp : 0 < p) :
    StandardPhase p Be where
  all := false
  choose x := C.phase (residueIndex (Nat.gcd_pos_of_pos_left _ hp) x)
  compatible x := by
    let i : Fin (Nat.gcd p Be) := residueIndex (Nat.gcd_pos_of_pos_left Be hp) x
    have h := C.compatible i
    have hi : (i.val : ℤ) = x % (Nat.gcd p Be : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by
        exact_mod_cast (Nat.gcd_pos_of_pos_left Be hp).ne'))
    change C.phase i ≡ x [ZMOD (Nat.gcd p Be : ℤ)]
    exact h.trans (by rw [hi]; exact Int.emod_emod _ _)
  stable := by
    intro x y he
    have e : residueIndex (Nat.gcd_pos_of_pos_left Be hp) x =
        residueIndex (Nat.gcd_pos_of_pos_left Be hp) y :=
      Fin.ext (congrArg Int.toNat he)
    exact congrArg C.phase e

end LargePhases

/-- Choose the preliminary trial shift and then choose one safe representative
in each prescribed residue class. -/
theorem exists_largePhases {p Be copies trials : ℕ} {h₀ : ℤ}
    (M : PhaseOffsets Be copies trials h₀) (early : Finset ℤ) (center : ℤ) (fault : ℤ → Prop)
    (hp : 0 < p) (hBe : 0 < Be) (K : ℕ)
    (htrials : early.card * (Be * copies) ^ 2 < trials)
    (hcopies : (early.card ^ 4 + early.card ^ 3) * K < copies)
    (htrialBound : ∀ i, M.trial i < p)
    (hfault : ∀ (j : Fin Be) (s : ℤ),
      ((Finset.univ : Finset (Fin copies)).filter (fun i => fault (center - M.offset (j, i) + s))).card ≤ K)
    (hh : 0 ≤ h₀) :
    Nonempty (LargePhases p Be copies trials M early center fault) := by
  have htInj : Function.Injective (fun i => M.trial i % (p : ℤ)) := by
    intro i j he
    change M.trial i % (p : ℤ) = M.trial j % (p : ℤ) at he
    rw [Int.emod_eq_of_lt (M.trial_pos i).le (htrialBound i),
      Int.emod_eq_of_lt (M.trial_pos j).le (htrialBound j)] at he
    by_contra hn
    have := M.trial_separated i j hn
    rw [he, sub_self, abs_zero] at this
    omega
  obtain ⟨i, hi⟩ := exists_trial_avoid early M.trial M.offset (p : ℤ) htInj (by
    simpa only [Fintype.card_prod, Fintype.card_fin] using htrials)
  let g := Nat.gcd p Be
  have hg : 0 < (g : ℤ) := by exact_mod_cast Nat.gcd_pos_of_pos_left Be hp
  have hgB : (g : ℤ) ≤ (Be : ℤ) := by exact_mod_cast Nat.gcd_le_right p hBe
  have hgd : (g : ℤ) ∣ (Be : ℤ) := by exact_mod_cast Nat.gcd_dvd_right p Be
  have hchoose (θ : Fin g) :
      ∃ j : Fin Be × Fin copies, center - M.offset j ≡ (θ.val : ℤ) [ZMOD (g : ℤ)] ∧
      ∀ s ∈ PhaseChecks early (M.trial i), ¬ fault (center - M.offset j + s) := by
    let r := (center - θ.val) % (g : ℤ)
    have hr₀ : 0 ≤ r := Int.emod_nonneg _ hg.ne'
    have hr₁ : r < (g : ℤ) := Int.emod_lt_of_pos _ hg
    let j : Fin Be := ⟨r.toNat, by omega⟩
    obtain ⟨k, hk⟩ := exists_avoiding_finset (A := Fin copies) (PhaseChecks early (M.trial i))
      (fun s k => fault (center - M.offset (j, k) + s)) K (fun s _ => hfault j s) (by
        rw [Fintype.card_fin]
        exact (Nat.mul_le_mul_right K (PhaseChecks.card_le ..)).trans_lt hcopies)
    refine ⟨(j, k), ?_, hk⟩
    have hmod : M.offset (j, k) ≡ (j.val : ℤ) [ZMOD (Be : ℤ)] :=
      (M.offset_mod (j, k)).trans (Int.emod_eq_of_lt (by positivity)
        (by exact_mod_cast j.isLt)).symm
    have hej : (j.val : ℤ) = r := Int.toNat_of_nonneg hr₀
    have hp' : M.offset (j, k) ≡ center - θ.val [ZMOD (g : ℤ)] :=
      (hmod.of_dvd hgd).trans (by rw [hej]; exact Int.emod_emod _ _)
    apply Int.modEq_iff_dvd.mpr
    have hd := Int.modEq_iff_dvd.mp hp'.symm
    convert hd using 1
    ring
  choose j hj hs using hchoose
  exact ⟨⟨i, j, hj, hs, hi⟩⟩

/-- Bounding and separating the candidate origins lets the local fault bound
apply to every slot of the phase menu. -/
theorem fault_budget_on_menu {Be copies trials : ℕ} {h₀ : ℤ}
    (M : PhaseOffsets Be copies trials h₀) (j : Fin Be)
    {B H center : ℤ} (g : ℕ) (R : EpisodeLocal.References)
    (ordinary : Fin (g + 1) → EpisodeLocal.Window) (extra : EpisodeLocal.Window)
    (hB : 0 < B) (hH : 0 ≤ H) (hR : R.Spacing B H)
    (hOrd : ∀ j, (ordinary j).Spacing B H) (hExtra : extra.Spacing B H)
    (hsmall : ∀ i : Fin copies, 0 ≤ M.offset (j, i) ∧ M.offset (j, i) ≤ H)
    (hspan : H < B) (hh : 0 ≤ h₀) (trial : Fin trials) (s : ℤ) :
    ((Finset.univ : Finset (Fin copies)).filter
      (fun i => EpisodeLocal.Fault R ordinary extra B (center - M.offset (j, i) + s))).card ≤
      2 + 6 * (3 * (g + 1) + 3) := by
  have hδ (i : Fin copies) : |-(M.offset (j, i))| ≤ H := by
    rw [abs_neg, abs_of_nonneg (hsmall i).1]
    exact (hsmall i).2
  have hmod (i k : Fin copies) (he : i ≠ k) : (-M.offset (j, i)) % B ≠ (-M.offset (j, k)) % B := by
    intro e
    have hdiv := Int.modEq_iff_dvd.mp (show -M.offset (j, i) ≡ -M.offset (j, k) [ZMOD B] from e)
    have hlt : |-M.offset (j, k) - -M.offset (j, i)| < B := by
      have := hsmall i
      have := hsmall k
      exact abs_lt.mpr ⟨by omega, by omega⟩
    have h0 := Int.eq_zero_of_abs_lt_dvd hdiv hlt
    have hd := M.offset_separated (j, i) (j, k) trial trial
      (fun h => he (congrArg Prod.snd h))
    have e : M.offset (j, i) = M.offset (j, k) := by omega
    rw [e, sub_self, abs_zero, sub_self, abs_zero] at hd
    omega
  simpa only [sub_eq_add_neg, add_right_comm center] using
    EpisodeLocal.card_faults (Finset.univ : Finset (Fin copies)) R ordinary extra
      (t := center + s) (fun i => -M.offset (j, i)) hB hH hR hOrd hExtra
      (fun i _ => hδ i) (fun i _ j _ he => hmod i j he)

end StarHeight.Params
