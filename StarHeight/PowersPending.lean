module

public import StarHeight.PowersContacts
public import StarHeight.PowersFlow

@[expose] public section

namespace StarHeight.Powers
open OAI.GeneralizedStarHeight

variable {α M : Type*} [Monoid M] [Finite M]
variable {C : Set (List α)} {L p m : ℕ} {f : ℤ → α} {left right : ℤ}

/-- The evidence of a mark on the visible left of a cut. -/
structure BeforeCut (R : Mark C L f left right) (i : ℤ) : Prop where
  long : R.start + (L : ℤ) ≤ i
  inside : i ≤ R.stop
  aligned : R.Aligned i

/-- The evidence of a mark on the visible right of a cut. -/
structure AfterCut (R : Mark C L f left right) (i : ℤ) : Prop where
  long : i + (L : ℤ) ≤ R.stop
  inside : R.start ≤ i
  aligned : R.Aligned i

variable {B : Bounds C L p} {T : FreeMonoid α →* M} {S : BinarySumScheme M m}

/-- The accumulated left test of a cut core, evaluated at the true core input. -/
def LeftPartial (p : ℕ) (S : BinarySumScheme M m) (U : ℤ → State M)
    (R : Mark C L f left right) (i : ℤ) : Prop :=
  ∃ s : ℕ, i - R.coreLeft p = (R.word.length : ℤ) * s ∧
    cutLeft S (monoidPeriod M) (U (R.coreLeft p)) s

/-- A left test together with evidence for the marked interval being read. -/
def Pending (p : ℕ) (S : BinarySumScheme M m) (U : ℤ → State M)
    (R : Mark C L f left right) (i : ℤ) : Prop :=
  BeforeCut R i ∧ LeftPartial p S U R i

theorem LeftPartial.finish {x : State M} {U : ℤ → State M} {R : Mark C L f left right} {i : ℤ}
    (F : Follows B f left right S T x U) (H : LeftPartial p S U R i) {q : ℕ} {y : State M}
    (hcount : R.coreRight p - i = (R.word.length : ℤ) * q)
    (hQ : cutRight S (monoidPeriod M) (T (FreeMonoid.ofList R.word)) y q) :
    U (R.coreRight p) = y := by
  obtain ⟨s, hs, hP⟩ := H
  have h := (Mark.coreCopies_spec B R).1
  have hsum : (R.word.length : ℤ) * (R.coreCopies B : ℕ) = (R.word.length : ℤ) * (s + q : ℕ) := by
    rw [Nat.cast_add, mul_add]
    omega
  have hn : (R.word.length : ℤ) ≠ 0 := by have := R.word_pos; omega
  have he : R.coreCopies B = s + q := by exact_mod_cast mul_left_cancel₀ hn hsum
  rw [F.core R, he]
  exact cut_sound S monoidPeriod_pos hP hQ

theorem Pending.enter {x : State M} {U : ℤ → State M} {R Q : Mark C L f left right} {i : ℤ}
    (F : Follows B f left right S T x U) (H : Pending p S U R i) (hQ : AfterCut Q i) :
    LeftPartial p S U Q i := by
  rcases Mark.contact B H.1.long hQ.long H.1.inside hQ.inside H.1.aligned hQ.aligned with
    ⟨rfl, _, _⟩ | Hc
  · exact H.2
  · have hR := Mark.coreRight_eq_shared B Hc
    have hQ := Mark.coreLeft_eq_shared B Hc
    have hU := H.2.finish F (q := 0) (y := 0) (by simp [hR])
      (cutRight_zero S _ (T (FreeMonoid.ofList R.word)))
    refine ⟨0, by simp [hQ], ?_⟩
    rw [hQ, ← hR, hU]
    exact cutLeft_zero S _

theorem Pending.finish {x : State M} {U : ℤ → State M} {R Q : Mark C L f left right} {i : ℤ}
    (F : Follows B f left right S T x U) (H : Pending p S U R i) (hQ : AfterCut Q i)
    {q : ℕ} {y : State M} (hcount : Q.coreRight p - i = (Q.word.length : ℤ) * q)
    (hTest : cutRight S (monoidPeriod M) (T (FreeMonoid.ofList Q.word)) y q) :
    U (Q.coreRight p) = y :=
  (H.enter F hQ).finish F hcount hTest

omit [Monoid M] [Finite M] in
theorem LeftPartial.pad {U : ℤ → State M} {R : Mark C L f left right} {i j : ℤ}
    (H : LeftPartial p S U R i) {N : ℕ} (hN : monoidPeriod M * m ∣ N)
    (hlen : j - i = (R.word.length : ℤ) * N) : LeftPartial p S U R j := by
  obtain ⟨s, hs, hP⟩ := H
  refine ⟨s + N * 1, ?_, (cutLeft_add_period S monoidPeriod_pos hN _ _ _).mpr hP⟩
  rw [Nat.mul_one, Nat.cast_add, mul_add]
  omega

theorem lift_initial_mark {a b : ℤ} (ha : left ≤ a) (hb : b ≤ right)
    {I : Mark C L f a b} (h : I.start = a) (hA : I.Aligned a) :
    ∃ R : Mark C L f left right, ∃ hR : Mark.Visible a b R, R.clip a b ha hb hR = I ∧
      AfterCut R a := by
  obtain ⟨R, hR, rfl⟩ := Mark.exists_clip_eq ha hb I
  change max a R.start = a at h
  have hv := hR
  unfold Mark.Visible at hv
  exact ⟨R, hR, rfl, ⟨by omega, by omega, hA⟩⟩

theorem lift_final_mark {a b : ℤ} (ha : left ≤ a) (hb : b ≤ right)
    {I : Mark C L f a b} (h : I.stop = b) (hA : I.Aligned b) :
    ∃ R : Mark C L f left right, ∃ hR : Mark.Visible a b R, R.clip a b ha hb hR = I ∧
      BeforeCut R b := by
  obtain ⟨R, hR, rfl⟩ := Mark.exists_clip_eq ha hb I
  change min b R.stop = b at h
  have hv := hR
  unfold Mark.Visible at hv
  exact ⟨R, hR, rfl, ⟨by omega, by omega, hA⟩⟩

end StarHeight.Powers
