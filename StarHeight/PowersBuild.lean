module

public import StarHeight.PowersOrdinary

@[expose] public section

namespace StarHeight.Powers
open OAI.GeneralizedStarHeight

variable {α M : Type*} [Monoid M] [Finite M]
variable {C : Set (List α)} {L p m : ℕ} {f : ℤ → α}
variable {left right a b : ℤ} {B : Bounds C L p}
variable {T : FreeMonoid α →* M} {S : BinarySumScheme M m}
variable {x : State M} {U : ℤ → State M}

inductive StartPlan (p : ℕ) (S : BinarySumScheme M m) (T : FreeMonoid α →* M)
    (U : ℤ → State M) (f : ℤ → α) (C : Set (List α)) (L : ℕ) (left right a : ℤ) :
    Option (Mark C L f left right) → Prop where
  | endpoint (he : a = left) : StartPlan p S T U f C L left right a none
  | cut (R : Mark C L f left right) (q : ℕ)
      (hL : L ≤ q) (ha : R.coreLeft p ≤ a) (hA : R.Aligned a)
      (hCount : R.coreRight p - a = (R.word.length : ℤ) * q)
      (hQ : cutRight S (monoidPeriod M) (T (FreeMonoid.ofList R.word)) (U (R.coreRight p)) q) :
    StartPlan p S T U f C L left right a (some R)

inductive StopPlan (p : ℕ) (S : BinarySumScheme M m)
    (U : ℤ → State M) (f : ℤ → α) (C : Set (List α)) (L : ℕ) (left right b : ℤ) :
    Option (Mark C L f left right) → Prop where
  | endpoint (he : b = right) : StopPlan p S U f C L left right b none
  | cut (R : Mark C L f left right) (s : ℕ)
      (hL : L ≤ s) (hb : b ≤ R.coreRight p) (hB : R.Aligned b)
      (hCount : b - R.coreLeft p = (R.word.length : ℤ) * s)
      (hP : cutLeft S (monoidPeriod M) (U (R.coreLeft p)) s) :
    StopPlan p S U f C L left right b (some R)

private theorem Bounds.long_pos (B : Bounds C L p) : 0 < L := by
  have h := B.long
  have hp : 0 ≤ (p : ℤ)*p := mul_nonneg (by omega) (by omega)
  omega

private theorem word_mul_ge (R : Mark C L f left right) (n : ℕ) :
    (n : ℤ) ≤ (R.word.length : ℤ) * n := by
  have h : n ≤ R.word.length * n := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right n R.word_pos
  exact_mod_cast h

theorem StartPlan.position_pos {head : Option (Mark C L f left right)}
    (I : StartPlan p S T U f C L left right a head) :
    a ≤ head.elim a (·.coreRight p) := by
  cases I with
  | endpoint => exact le_rfl
  | cut R q _ _ _ hCount _ =>
    have h := word_mul_ge R q
    change a ≤ R.coreRight p
    omega

omit [Monoid M] [Finite M] in
theorem StopPlan.position_le {tail : Option (Mark C L f left right)}
    (I : StopPlan p S U f C L left right b tail) :
    tail.elim b (·.coreLeft p) ≤ b := by
  cases I with
  | endpoint => exact le_rfl
  | cut R s _ _ _ hCount _ =>
    have h := word_mul_ge R s
    change R.coreLeft p ≤ b
    omega

private theorem StartPlan.frame_data (B : Bounds C L p)
    {head : Option (Mark C L f left right)}
    (I : StartPlan p S T U f C L left right a head)
    (hb : head.elim a (·.coreRight p) ≤ b) :
    (head = none → a = left) ∧
    ∀ R : Mark C L f left right, head = some R →
      Mark.Visible a b R ∧ R.start ≤ a ∧ R.coreLeft p ≤ a ∧ a < R.coreRight p := by
  cases I with
  | endpoint h => exact ⟨fun _ => h, by simp⟩
  | cut R q hL ha hA hCount hQ =>
    have hpos := B.long_pos
    have h := word_mul_ge R q
    have h₁ := Mark.coreLeft_range B R
    have h₂ := Mark.coreRight_range B R
    change R.coreRight p ≤ b at hb
    refine ⟨by simp, fun Q hQ' => ?_⟩
    cases Option.some.inj hQ'
    unfold Mark.Visible
    exact ⟨by omega, by omega, ha, by omega⟩

omit [Monoid M] [Finite M] in
private theorem StopPlan.frame_data (B : Bounds C L p)
    {tail : Option (Mark C L f left right)}
    (I : StopPlan p S U f C L left right b tail)
    (ha : a ≤ tail.elim b (·.coreLeft p)) :
    (tail = none → b = right) ∧
    ∀ R : Mark C L f left right, tail = some R →
      Mark.Visible a b R ∧ b ≤ R.stop ∧ b ≤ R.coreRight p ∧ R.coreLeft p < b := by
  cases I with
  | endpoint h => exact ⟨fun _ => h, by simp⟩
  | cut R s hL hb hA hCount hQ =>
    have hpos := B.long_pos
    have h := word_mul_ge R s
    have h₁ := Mark.coreLeft_range B R
    have h₂ := Mark.coreRight_range B R
    change a ≤ R.coreLeft p at ha
    refine ⟨by simp, fun Q hQ' => ?_⟩
    cases Option.some.inj hQ'
    unfold Mark.Visible
    exact ⟨by omega, by omega, hb, by omega⟩

private theorem StartPlan.initial (D : Frame B f left right a b)
    (I : StartPlan p S T U f C L left right a D.head) :
    ∃ R : Option (Mark C L f a b),
      Initial p f a b C L S T (D.head.elim (some (U a)) (fun _ => none)) R D.innerLeft (U D.innerLeft) ∧
        ∀ R' : Mark C L f a b, R = some R' → ∃ Q : Mark C L f left right, D.head = some Q ∧
          ∃ hv : Mark.Visible a b Q, Q.clip a b D.left_le D.right_le hv = R' := by
  cases h : D.head with
  | none =>
    simp only [Frame.innerLeft, h, Option.elim]
    exact ⟨none, .endpoint (U a), by simp⟩
  | some R =>
    rw [h] at I
    cases I with
    | cut R q hL ha hA hCount hQ =>
      have hV := (D.head_some R h).1
      let Q := R.clip a b D.left_le D.right_le hV
      have h₁ : Q.start = a := max_eq_left (D.head_some R h).2.1
      have h₂ : Q.Aligned a := hA
      have h₃ : Q.coreRight p = R.coreRight p := D.clipped_right hV (D.different R h)
      simp only [Frame.innerLeft, h, Option.elim]
      refine ⟨some Q, ?_, ?_⟩
      · rw [← h₃]
        exact .cut Q h₁ h₂ (by rwa [h₃]) (by rwa [h₃])
      · rintro R' hR'
        exact ⟨R, rfl, hV, Option.some.inj hR'⟩

omit [Monoid M] [Finite M] in
private theorem StopPlan.final (D : Frame B f left right a b)
    (I : StopPlan p S U f C L left right b D.tail) :
    ∃ R : Option (Mark C L f a b),
      Final p f a b C L S (D.tail.elim (some (U b)) (fun _ => none)) R D.innerRight (U D.innerRight) ∧
        ∀ R' : Mark C L f a b, R = some R' → ∃ Q : Mark C L f left right, D.tail = some Q ∧
          ∃ hv : Mark.Visible a b Q, Q.clip a b D.left_le D.right_le hv = R' := by
  cases h : D.tail with
  | none =>
    simp only [Frame.innerRight, h, Option.elim]
    exact ⟨none, .endpoint (U b), by simp⟩
  | some R =>
    rw [h] at I
    cases I with
    | cut R s hL hb hA hCount hQ =>
      have hV := (D.tail_some R h).1
      let Q := R.clip a b D.left_le D.right_le hV
      have h₁ : Q.stop = b := min_eq_left (D.tail_some R h).2.1
      have h₂ : Q.Aligned b := hA
      have h₃ : Q.coreLeft p = R.coreLeft p :=
        D.clipped_left hV (fun h' => D.different R h' h)
      simp only [Frame.innerRight, h, Option.elim]
      refine ⟨some Q, ?_, ?_⟩
      · rw [← h₃]
        exact .cut Q h₁ h₂ (by rwa [h₃]) (by rwa [h₃])
      · rintro R' hR'
        exact ⟨R, rfl, hV, Option.some.inj hR'⟩

theorem ordinary_of_plans (F : Follows B f left right S T x U)
    (ha : left ≤ a) (hb : b ≤ right) {head tail : Option (Mark C L f left right)}
    (I : StartPlan p S T U f C L left right a head) (J : StopPlan p S U f C L left right b tail)
    (hle : head.elim a (·.coreRight p) ≤ tail.elim b (·.coreLeft p)) :
    Ordinary B S T f a b (head.elim (some (U a)) (fun _ => none))
      (tail.elim (some (U b)) (fun _ => none)) := by
  have hI := I.frame_data B (hle.trans J.position_le)
  have hJ := J.frame_data B (I.position_pos.trans hle)
  let D : Frame B f left right a b := {
    left_le := ha
    right_le := hb
    head := head
    tail := tail
    head_none := hI.1
    tail_none := hJ.1
    head_some := hI.2
    tail_some := hJ.2
    different := fun R h h' => by
      rw [h, h'] at hle
      exact (not_lt_of_ge hle) (Mark.core_pos B R) }
  obtain ⟨R, hR, hRc⟩ := StartPlan.initial D I
  obtain ⟨Q, hQ, hQc⟩ := StopPlan.final D J
  have hBR : Mark.Boundary (C := C) (L := L) (p := p) (f := f) (left := left) (right := right)
      D.innerRight := by
    cases he : tail with
    | none =>
      have ht := hJ.1 he
      simpa only [Frame.innerRight, D, he, Option.elim, ht] using
        (Mark.boundary_right (f := f) (left := left) (right := right) B)
    | some R =>
      simpa only [Frame.innerRight, D, he, Option.elim] using Mark.boundary_coreLeft B R
  have hBL : Mark.Boundary (C := C) (L := L) (p := p) (f := f) (left := left) (right := right)
      D.innerLeft := by
    cases he : head with
    | none =>
      have ht := hI.1 he
      simpa only [Frame.innerLeft, D, he, Option.elim, ht] using
        (Mark.boundary_left (f := f) (left := left) (right := right) B)
    | some R =>
      simp only [Frame.innerLeft, D, he, Option.elim]
      intro Q
      rcases lt_trichotomy R.start Q.start with h | h | h
      · exact .inl (Mark.core_disjoint B h)
      · exact .inr (le_of_eq (congrArg (Mark.coreRight · p) (Mark.eq_of_start B h).symm))
      · exact .inr ((Mark.core_disjoint B h).trans (Mark.core_pos B R).le)
  have hW := Walk.of_follows F (ha.trans D.le_innerLeft) hle (D.innerRight_le.trans hb) hBL hBR
  refine ⟨D.innerLeft, D.innerRight, U D.innerLeft, U D.innerRight, R, Q, hR, hQ, ?_,
    D.walk_restrict le_rfl le_rfl hW⟩
  intro K hK hK'
  obtain ⟨R', hR', hRv, hRe⟩ := hRc K hK
  obtain ⟨Q', hQ', hQv, hQe⟩ := hQc K hK'
  have he := Mark.clip_injective B ha hb (hRe.trans hQe.symm)
  exact D.different R' hR' (he.symm ▸ hQ')

end StarHeight.Powers
