module

public import StarHeight.EarlyTranslate
public import StarHeight.DeepActual
public import StarHeight.EpisodeEarlyProgram

@[expose] public section

namespace StarHeight.EarlyPlan.Program

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint EarlyEnds
open scoped Classical

/-- The transmitted row for one bounded head displacement. -/
structure AdvancedRow (r : ℕ) where
  headFault : Bool
  smallMarker : Bool
  largeMarker : Bool
  near : Bool
  pure : Bool
  standard : Bool
  wrapped : Bool
  contactMarked : Bool
  reference : Fin 3 → Bool → Fin (2^r)


noncomputable instance (r : ℕ) : Fintype (AdvancedRow r) := by
  classical
  exact Fintype.ofEquiv (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × (Fin 3 → Bool → Fin (2^r)))
    { toFun := fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2.1,
        p.2.2.2.2.2.2.1,p.2.2.2.2.2.2.2.1,p.2.2.2.2.2.2.2.2⟩
      invFun := fun R => (R.headFault,R.smallMarker,R.largeMarker,R.near,R.pure,R.standard,R.wrapped,R.contactMarked,R.reference)
      left_inv := by rintro ⟨_,_,_,_,_,_,_,_,_⟩; rfl
      right_inv := by intro R; cases R; rfl }


/-- The message has a type fixed by the early displacement range and the
priority modulus. Its size is independent of the terminal parameters. -/
structure AdvancedHead (h r : ℕ) where
  originStandard : Bool
  originResidue : Fin (2^r)
  rows : Fin (2*h+1) → AdvancedRow r


noncomputable instance (h r : ℕ) : Fintype (AdvancedHead h r) := by
  classical
  exact Fintype.ofEquiv (Bool × Fin (2^r) × (Fin (2*h+1) → AdvancedRow r))
    { toFun := fun p => ⟨p.1,p.2.1,p.2.2⟩
      invFun := fun M => (M.originStandard,M.originResidue,M.rows)
      left_inv := by rintro ⟨_,_,_⟩; rfl
      right_inv := by intro M; cases M; rfl }

/-- A signed displacement inside the head is a coordinate of the message. -/
def AdvancedHead.index (h : ℕ) (a : ℤ) (ha : |a| ≤ h) : Fin (2*h+1) :=
  ⟨(a+h).toNat, by have := abs_le.mp ha; omega⟩

@[simp] theorem AdvancedHead.index_val (h : ℕ) (a : ℤ) (ha : |a| ≤ h) :
    ((AdvancedHead.index h a ha).val : ℤ) = a+h := Int.toNat_of_nonneg (by have := abs_le.mp ha; omega)

def AdvancedHead.displacement {h : ℕ} (i : Fin (2*h+1)) : ℤ := (i.val : ℤ)-h

@[simp] theorem AdvancedHead.displacement_index (h : ℕ) (a : ℤ) (ha : |a| ≤ h) :
    AdvancedHead.displacement (AdvancedHead.index h a ha) = a := by
  simp only [AdvancedHead.displacement,AdvancedHead.index_val,add_sub_cancel_right]

/-- A standard phase's provisional displacement is the sole multiple of
`period` in the preliminary normalization interval. -/
def AdvancedHead.standardDisplacement (period lead : ℤ) : ℤ := ((-lead)/period)*period

def AdvancedRow.normalizedDifference {r : ℕ} (R : AdvancedRow r) (originStandard : Bool)
    (period lead residue : ℤ) : ℤ :=
  let δ := residue - if R.wrapped then period else 0
  let a := AdvancedHead.standardDisplacement period lead
  if originStandard then if R.standard then 0 else a+δ
  else if R.standard then δ-a else δ

private theorem standardDisplacement_unique (period lead x : ℤ) (hp : 0 < period)
    (hlo : -lead-period < x) (hhi : x ≤ -lead) (hdiv : period ∣ x) :
    x = AdvancedHead.standardDisplacement period lead := by
  have he := Int.emod_add_mul_ediv (-lead) period
  have hl := Int.emod_nonneg (-lead) hp.ne'
  have hh := Int.emod_lt_of_pos (-lead) hp
  let y := AdvancedHead.standardDisplacement period lead
  have hY : y = ((-lead)/period)*period := rfl
  rw [mul_comm period] at he
  have hly : -lead-period < y := by omega
  have hhy : y ≤ -lead := by omega
  have hdy : period ∣ y := ⟨((-lead)/period),by rw [hY,mul_comm]⟩
  exact DeepHead.same_standard_displacement hp hlo hhi hly hhy hdiv hdy

theorem AdvancedRow.normalizedDifference_correct {r : ℕ} (R : AdvancedRow r)
    (originStandard : Bool) {period lead x y residue : ℤ} (hp : 0 < period)
    (hx : -lead-period < x ∧ x ≤ -lead) (hy : -lead-period < y ∧ y ≤ -lead)
    (hWrap : R.wrapped = true ↔ y < x) (hResidue : residue = (y-x)%period)
    (hX : originStandard = true → period ∣ x) (hY : R.standard = true → period ∣ y) :
    R.normalizedDifference originStandard period lead residue =
      (if R.standard then 0 else y) - (if originStandard then 0 else x) := by
  have hDiff := DeepHead.normalization_difference_bit hp hx.1 hx.2 hy.1 hy.2
  rw [← hResidue] at hDiff
  have hDiff' : y-x = residue - (if R.wrapped then period else 0) := by
    by_cases he : R.wrapped = true
    · simpa only [he,hWrap.mp he,ite_true] using hDiff
    · simpa only [Bool.eq_false_iff.mpr he,Bool.false_eq_true,mt hWrap.mpr he,ite_false] using hDiff
  dsimp only [AdvancedRow.normalizedDifference]
  rw [←hDiff']
  cases hx' : originStandard <;> cases hy' : R.standard
  · rfl
  · have h := standardDisplacement_unique period lead y hp hy.1 hy.2 (hY hy')
    simp only [Bool.false_eq_true,ite_false,ite_true]
    omega
  · have h := standardDisplacement_unique period lead x hp hx.1 hx.2 (hX hx')
    simp only [Bool.false_eq_true,ite_false,ite_true]
    omega
  · simp only [ite_true,sub_zero]

/-- Recover the separation of the actual normalized bases at an unmarked
contact by adding the displacement of the two origins. -/
theorem AdvancedRow.unmarkedContact_difference {r : ℕ} (R : AdvancedRow r)
    (originStandard : Bool) {period lead x y residue s t base normal : ℤ} (hp : 0 < period)
    (hx : -lead-period < x ∧ x ≤ -lead) (hy : -lead-period < y ∧ y ≤ -lead)
    (hWrap : R.wrapped = true ↔ y < x) (hResidue : residue = (y-x)%period)
    (hX : originStandard = true → period ∣ x) (hY : R.standard = true → period ∣ y)
    (ht : base = t+(if R.standard then 0 else y))
    (hs : normal = s+(if originStandard then 0 else x)) :
    base-normal = t-s+R.normalizedDifference originStandard period lead residue := by
  rw [ht,hs,R.normalizedDifference_correct originStandard hp hx hy hWrap hResidue hX hY]
  ring


theorem AdvancedRow.residue_eq_of_crt {period n p : ℕ} {x y : ℤ}
    (hperiod : period = n.lcm p) (hn : 0 < n) (hp : 0 < p)
    (hx : 0 ≤ x ∧ x < period) (hy : 0 ≤ y ∧ y < period)
    (hn' : x ≡ y [ZMOD (n:ℤ)]) (hp' : x ≡ y [ZMOD (p:ℤ)]) : x=y := by
  have h : (period : ℤ) ∣ y-x := by
    rw [hperiod, Int.ofNat_dvd_left]
    exact Nat.lcm_dvd (Int.ofNat_dvd_left.mp (Int.modEq_iff_dvd.mp hn'))
      (Int.ofNat_dvd_left.mp (Int.modEq_iff_dvd.mp hp'))
  have hP : (0:ℤ) < period := by exact_mod_cast (hperiod.symm ▸ Nat.lcm_pos hn hp)
  have hab : |y-x| < period := abs_lt.mpr ⟨by omega,by omega⟩
  have hCast : ((y-x).natAbs:ℤ) < (period : ℤ).natAbs := by
    simp only [Int.natCast_natAbs,abs_of_pos hP]
    exact hab
  have hNat : (y-x).natAbs < (period : ℤ).natAbs := by exact_mod_cast hCast
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h hNat)).symm

/-- The relative disagreement can be recovered from the normalized-base
advance and the early residue of the original normalization. -/
def AdvancedHead.disagreementResidue {h r : ℕ} (M : AdvancedHead h r) (q d : ℤ) : ℤ :=
  (q+(M.originResidue.val:ℤ)-d) % (2:ℤ)^r

theorem AdvancedHead.disagreementResidue_correct {h r : ℕ} (M : AdvancedHead h r)
    {q d α : ℤ} (hα : (M.originResidue.val:ℤ) = α % (2:ℤ)^r) :
    M.disagreementResidue q d = (q+α-d) % (2:ℤ)^r := by
  unfold AdvancedHead.disagreementResidue
  rw [hα]
  apply (Int.ModEq.add_right _ ((Int.mod_modEq α ((2:ℤ)^r)).add_left q)).eq

/-- In the advanced late band all marked contacts are deleted. The true
marked base is at least two widths before the contact. -/
theorem advanced_marked_gate {E : Scale} {q s h base α H U : ℤ}
    (hShift : |h-s| ≤ H) (hBounds : H+U ≤ E.width) (hα : -U ≤ α)
    (hLate : E.restartLength-20*E.width ≤ q-(s+α)) (hb : base ≤ h-2*E.width) :
    E.restartLength-19*E.width ≤ q-base := by
  have he := (abs_le.mp hShift).2
  omega

variable {α M W : Type*} [Monoid M] [Fintype M] [AddCommGroup W] {g K r d N : ℕ}
  (P : Program α W M g K r d N)

/-- In an unmarked head with the common continuation, the secondary test
uses the reconstructed distance and clock, with no absolute positions. -/
def AdvancedRow.secondary {r : ℕ} (R : AdvancedRow r) (E : Scale) (span bound : ℤ)
    (clockBad : Prop) (distance : ℤ) : Prop :=
  R.headFault = false ∧ R.smallMarker = false ∧ distance < E.stop ∧
    distance < E.upper (distance%E.modulus) ∧
    ((R.largeMarker = false ∧ clockBad) ∨ E.ordinaryFault span bound R.standard distance) ∧
    R.contactMarked = false

end StarHeight.EarlyPlan.Program
