module

public import StarHeight.ParamsNormalize

@[expose] public section

namespace StarHeight.DeepNormalization

open StarHeight.Params

/-- The unique provisional displacement of a phase already standard. -/
def standardProvisional (P U : ℤ) : ℤ := P * (-U / P)

theorem standard_provisional_spec {P U : ℤ} (hP : 0 < P) :
    -U - P < standardProvisional P U ∧ standardProvisional P U ≤ -U ∧
      P ∣ standardProvisional P U := by
  have h := Int.emod_add_mul_ediv (-U) P
  have h₀ := Int.emod_nonneg (-U) hP.ne'
  have h₁ := Int.emod_lt_of_pos (-U) hP
  unfold standardProvisional
  exact ⟨by omega, by omega, dvd_mul_right _ _⟩

/-- Decode a displacement difference from its residue and three booleans,
including the two flags that suppress provisional shifts at standard phases. -/
def decodeDifference (P U e : ℤ) (wrapped stdBase stdShift : Bool) : ℤ :=
  let d := e - (if wrapped then P else 0)
  match stdBase, stdShift with
  | false, false => d
  | true, false => standardProvisional P U + d
  | false, true => d - standardProvisional P U
  | true, true => 0

theorem decodeDifference_spec {P U x y e : ℤ} (hP : 0 < P)
    (hx₀ : -U - P < x) (hx₁ : x ≤ -U) (hy₀ : -U - P < y) (hy₁ : y ≤ -U)
    (he : e = (y - x) % P) {stdX stdY : Bool}
    (hx : stdX = true → P ∣ x) (hy : stdY = true → P ∣ y) :
    decodeDifference P U e (decide (y < x)) stdX stdY =
      (if stdY then 0 else y) - (if stdX then 0 else x) := by
  have hd := DeepHead.normalization_difference_bit hP hx₀ hx₁ hy₀ hy₁
  rw [← he] at hd
  have ⟨hp₀, hp₁, hp₂⟩ := standard_provisional_spec (P := P) (U := U) hP
  cases stdX <;> cases stdY
  · simpa [decodeDifference, decide_eq_true_eq] using hd.symm
  · have eY := DeepHead.same_standard_displacement hP hy₀ hy₁ hp₀ hp₁ (hy rfl) hp₂
    simp only [decodeDifference, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    rw [← hd]
    omega
  · have eX := DeepHead.same_standard_displacement hP hx₀ hx₁ hp₀ hp₁ (hx rfl) hp₂
    simp only [decodeDifference, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    rw [← hd]
    omega
  · simp [decodeDifference]

/-- The simultaneous residue transported by the sender only requires the
wrap bit. This is the unique residue in the intersection of the two periods. -/
theorem congruent_difference_residue {A p : ℕ} {x y e γ : ℤ}
    (hxy : (A : ℤ) ∣ y - x) (he₀ : (A : ℤ) ∣ e)
    (hx : y - x ≡ γ [ZMOD (p : ℤ)])
    (he : e ≡ γ [ZMOD (p : ℤ)])
    (hel : 0 ≤ e ∧ e < (Nat.lcm A p : ℤ)) :
    e = (y - x) % (Nat.lcm A p : ℤ) := by
  have hA : y - x ≡ e [ZMOD (A : ℤ)] := hxy.modEq_zero_int.trans he₀.modEq_zero_int.symm
  have hP : y - x ≡ e [ZMOD (p : ℤ)] := hx.trans he.symm
  have hh := Int.modEq_and_modEq_iff_modEq_lcm.mp ⟨hA, hP⟩
  change (y - x) % (Nat.lcm A p : ℤ) = e % (Nat.lcm A p : ℤ) at hh
  rwa [Int.emod_eq_of_lt hel.1 hel.2, eq_comm] at hh

/-- Normalization is preserved by moving the origin through an integral
number of turns. -/
theorem normalize_period {α : Type*} {d : ℕ} (N : Normalization α d)
    {v : ℤ → α} {s t : ℤ} (hv : Function.Periodic v t) :
    N.normalize v (s + t) = N.normalize v s + t := by
  have he : shiftStream v t = v := funext hv
  have h := N.normalize_translate v t s
  rw [he] at h
  omega

theorem standard_at_turns {α : Type*} {d : ℕ} (N : Normalization α d)
    {v : ℤ → α} {s t : ℤ} (hv : Function.Periodic v t) (hs : N.normalize v s = s)
    (j : ℤ) :
    N.normalize v (s + j * t) = s + j * t := by
  have ht : Function.Periodic v (j * t) := hv.int_mul j
  rw [normalize_period N (s := s) ht, hs]


/-- The normalized point is a standard point of the same periodic stream. -/
theorem normalize_idempotent {α : Type*} {d : ℕ} (N : Normalization α d)
    (v : ℤ → α) (s : ℤ) :
    N.normalize v (N.normalize v s) = N.normalize v s := by
  classical
  by_cases hp : DeepCross.ShortPeriod d v
  · let w : ShortStream α d := ⟨v, hp⟩
    let c := w.template
    let S := N.phase c
    let a := w.phase + s
    have h := N.normalize_of_standard w s
    by_cases hs : S.isStandard a
    · have he : N.normalize v s = s := h hs
      rw [he]
      exact he
    · have hh := Classical.choose_spec
        (S.adjustmentExists N.periodMod_pos N.endpointMod_pos c.period_pos (N.coprime c) N.lead a)
      let z := Classical.choose
        (S.adjustmentExists N.periodMod_pos N.endpointMod_pos c.period_pos (N.coprime c) N.lead a)
      have hNorm : N.normalize v s = s + z := by
        simp only [Normalization.normalize, dite_eq_left hp]
        change s + N.offset c a = s + z
        change s + (if S.isStandard a then 0 else z) = s + z
        rw [ite_eq_right hs]
      have hop : a + z ≡ S.choose a [ZMOD (c.period : ℤ)] := hh.2.2.2
      have hd : (Nat.gcd c.period N.endpointMod : ℤ) ∣ (c.period : ℤ) := by
        exact_mod_cast Nat.gcd_dvd_left c.period N.endpointMod
      have he := S.stable ((hop.of_dvd hd).trans (S.compatible a))
      apply (N.normalize_of_standard w (N.normalize v s))
      rw [hNorm]
      change S.isStandard (w.phase + (s + z))
      rw [← add_assoc]
      exact .inr (by rwa [he])
  · simp [Normalization.normalize, hp]

theorem normalize_dvd_period_mod {α : Type*} {d : ℕ} (N : Normalization α d)
    (v : ℤ → α) (s : ℤ) :
    (N.periodMod : ℤ) ∣ N.normalize v s - s := by
  by_cases hp : DeepCross.ShortPeriod d v
  · let w : ShortStream α d := ⟨v, hp⟩
    let c := w.template
    let S := N.phase c
    let a := w.phase + s
    simp only [Normalization.normalize, dite_eq_left hp]
    change _ ∣ s + N.offset c a - s
    rw [add_sub_cancel_left, Normalization.offset]
    unfold StandardPhase.displacement
    split
    · exact dvd_zero _
    · have hh := Classical.choose_spec
        (S.adjustmentExists N.periodMod_pos N.endpointMod_pos c.period_pos (N.coprime c) N.lead a)
      exact (show (N.periodMod : ℤ) ∣ ((N.periodMod * N.endpointMod : ℕ) : ℤ) by
        push_cast
        exact dvd_mul_right _ _).trans hh.2.2.1
  · simp [Normalization.normalize, hp]

end StarHeight.DeepNormalization
