module

public import StarHeight.PowersWalk

@[expose] public section

namespace StarHeight.Powers
open OAI.GeneralizedStarHeight

variable {α M : Type*} [Monoid M] [Finite M]
variable {C : Set (List α)} {L p m : ℕ} {f : ℤ → α} {left right a b : ℤ}

/-- The incident ambient marks of an ordinary factor, including enough
evidence to preserve all its other core endpoints when it is clipped. -/
structure Frame (B : Bounds C L p) (f : ℤ → α) (left right a b : ℤ) where
  left_le : left ≤ a
  right_le : b ≤ right
  head : Option (Mark C L f left right)
  tail : Option (Mark C L f left right)
  head_none : head = none → a = left
  tail_none : tail = none → b = right
  head_some (R : Mark C L f left right) : head = some R →
    Mark.Visible a b R ∧ R.start ≤ a ∧ R.coreLeft p ≤ a ∧ a < R.coreRight p
  tail_some (R : Mark C L f left right) : tail = some R →
    Mark.Visible a b R ∧ b ≤ R.stop ∧ b ≤ R.coreRight p ∧ R.coreLeft p < b
  different (R : Mark C L f left right) : head = some R → tail ≠ some R

namespace Frame

variable {B : Bounds C L p} (D : Frame B f left right a b)

noncomputable def innerLeft : ℤ :=
  D.head.elim a (·.coreRight p)

noncomputable def innerRight : ℤ :=
  D.tail.elim b (·.coreLeft p)

include D in
theorem head_evidence :
    a = left ∨ ∃ I : Mark C L f left right, Mark.Visible a b I ∧
      I.start ≤ a ∧ I.coreLeft p ≤ a := by
  cases he : D.head with
  | none => exact .inl (D.head_none he)
  | some R =>
    obtain ⟨h, h', h'', _⟩ := D.head_some R he
    exact .inr ⟨R, h, h', h''⟩

include D in
theorem tail_evidence :
    b = right ∨ ∃ I : Mark C L f left right, Mark.Visible a b I ∧
      b ≤ I.stop ∧ b ≤ I.coreRight p := by
  cases he : D.tail with
  | none => exact .inl (D.tail_none he)
  | some R =>
    obtain ⟨h, h', h'', _⟩ := D.tail_some R he
    exact .inr ⟨R, h, h', h''⟩

theorem le_innerLeft : a ≤ D.innerLeft := by
  cases he : D.head with
  | none => simp [innerLeft, he]
  | some R => simpa only [innerLeft, he, Option.elim] using (D.head_some R he).2.2.2.le

theorem innerRight_le : D.innerRight ≤ b := by
  cases he : D.tail with
  | none => simp [innerRight, he]
  | some R => simpa only [innerRight, he, Option.elim] using (D.tail_some R he).2.2.2.le

theorem clipped_left {R : Mark C L f left right} (hR : Mark.Visible a b R)
    (he : D.head ≠ some R) :
    (R.clip a b D.left_le D.right_le hR).coreLeft p = R.coreLeft p := by
  apply Mark.coreLeft_clip B _ _ hR
  cases h : D.head with
  | none => exact .inl (D.head_none h)
  | some Q =>
    have hne : Q ≠ R := fun hn => he (hn ▸ h)
    exact .inr ⟨Q, (D.head_some Q h).1, (D.head_some Q h).2.1, hne⟩

theorem clipped_right {R : Mark C L f left right} (hR : Mark.Visible a b R)
    (he : D.tail ≠ some R) :
    (R.clip a b D.left_le D.right_le hR).coreRight p = R.coreRight p := by
  apply Mark.coreRight_clip B _ _ hR
  cases h : D.tail with
  | none => exact .inl (D.tail_none h)
  | some Q =>
    have hne : Q ≠ R := fun hn => he (hn ▸ h)
    exact .inr ⟨Q, (D.tail_some Q h).1, (D.tail_some Q h).2.1, hne⟩

theorem clipped_copies {R : Mark C L f left right} (hR : Mark.Visible a b R)
    (h₁ : D.head ≠ some R) (h₂ : D.tail ≠ some R) :
    (R.clip a b D.left_le D.right_le hR).coreCopies B = R.coreCopies B := by
  have he := (Mark.coreCopies_spec B (R.clip a b D.left_le D.right_le hR)).1
  rw [D.clipped_left hR h₁, D.clipped_right hR h₂] at he
  change R.coreRight p - R.coreLeft p = (R.word.length : ℤ) *
    ((R.clip a b D.left_le D.right_le hR).coreCopies B : ℕ) at he
  rw [(Mark.coreCopies_spec B R).1] at he
  have hp : (R.word.length : ℤ) ≠ 0 := by have := R.word_pos; omega
  exact_mod_cast (mul_left_cancel₀ hp he).symm

private theorem ordinary_lift {i : ℤ} (hi : D.innerLeft ≤ i) (hi' : i < D.innerRight)
    (h : Mark.OrdinaryStep (C := C) (L := L) (p := p) (f := f) (left := a) (right := b) i) :
    Mark.OrdinaryStep (C := C) (L := L) (p := p) (f := f) (left := left) (right := right) i := by
  intro R
  by_contra! hn
  have hR := Mark.visible_of_core_intersection B D.head_evidence D.tail_evidence
    ((D.le_innerLeft.trans hi).trans_lt hn.2) (hn.1.trans_lt (hi'.trans_le D.innerRight_le))
  have h₁ : D.head ≠ some R := by
    intro he
    simp only [innerLeft, he, Option.elim] at hi
    omega
  have h₂ : D.tail ≠ some R := by
    intro he
    simp only [innerRight, he, Option.elim] at hi'
    omega
  have h' := h (R.clip a b D.left_le D.right_le hR)
  rw [D.clipped_left hR h₁, D.clipped_right hR h₂] at h'
  rcases h' with h' | h' <;> omega

private theorem ordinary_restrict {i : ℤ} (hi : D.innerLeft ≤ i) (hi' : i < D.innerRight)
    (h : Mark.OrdinaryStep (C := C) (L := L) (p := p) (f := f) (left := left) (right := right) i) :
    Mark.OrdinaryStep (C := C) (L := L) (p := p) (f := f) (left := a) (right := b) i := by
  intro Q
  obtain ⟨R, hR, rfl⟩ := Mark.exists_clip_eq D.left_le D.right_le Q
  by_cases h₁ : D.head = some R
  · have h₂ := D.different R h₁
    right
    rw [D.clipped_right hR h₂]
    simpa only [innerLeft, h₁, Option.elim] using hi
  by_cases h₂ : D.tail = some R
  · left
    rw [D.clipped_left hR h₁]
    simpa only [innerRight, h₂, Option.elim] using hi'
  rw [D.clipped_left hR h₁, D.clipped_right hR h₂]
  exact h R

variable {S : BinarySumScheme M m} {T : FreeMonoid α →* M}

theorem walk_lift {i j : ℤ} {x y : State M} (hi : D.innerLeft ≤ i) (hj : j ≤ D.innerRight)
    (W : Walk B f a b S T i x j y) : Walk B f left right S T i x j y := by
  induction W with
  | refl => exact .refl _ _
  | @letter k _ W h₁ h₂ h₃ ih =>
    have hold := W.ordered
    exact .letter (ih (by omega)) (D.left_le.trans h₁) (h₂.trans_le D.right_le)
      (D.ordinary_lift (hi.trans hold) (by omega) h₃)
  | core Q W ih =>
    obtain ⟨R, hR, rfl⟩ := Mark.exists_clip_eq D.left_le D.right_le Q
    let Q := R.clip a b D.left_le D.right_le hR
    change Q.coreRight p ≤ D.innerRight at hj
    have hpos := Mark.core_pos B Q
    have hold : i ≤ Q.coreLeft p := W.ordered
    have hhead : D.head ≠ some R := by
      intro he
      have htail := D.different R he
      have hs : Q.coreRight p = R.coreRight p := D.clipped_right hR htail
      simp only [innerLeft, he, Option.elim] at hi
      omega
    have htail : D.tail ≠ some R := by
      intro he
      have hs : Q.coreLeft p = R.coreLeft p := D.clipped_left hR hhead
      simp only [innerRight, he, Option.elim] at hj
      omega
    have hbound : Q.coreLeft p ≤ D.innerRight := by omega
    have hv := ih hbound
    rw [D.clipped_left hR hhead] at hv
    have hW := Walk.core R hv
    rw [← D.clipped_copies hR hhead htail, ← D.clipped_right hR htail] at hW
    exact hW

theorem walk_restrict {i j : ℤ} {x y : State M} (hi : D.innerLeft ≤ i) (hj : j ≤ D.innerRight)
    (W : Walk B f left right S T i x j y) : Walk B f a b S T i x j y := by
  induction W with
  | refl => exact .refl _ _
  | @letter k _ W h₁ h₂ h₃ ih =>
    have hold := W.ordered
    exact .letter (ih (by omega)) (D.le_innerLeft.trans (hi.trans hold)) (by have := D.innerRight_le; omega)
      (D.ordinary_restrict (hi.trans hold) (by omega) h₃)
  | core R W ih =>
    have hpos := Mark.core_pos B R
    have hold := W.ordered
    have hhead : D.head ≠ some R := by
      intro he
      simp only [innerLeft, he, Option.elim] at hi
      omega
    have htail : D.tail ≠ some R := by
      intro he
      simp only [innerRight, he, Option.elim] at hj
      omega
    have hR : Mark.Visible a b R := Mark.visible_of_core_intersection B D.head_evidence D.tail_evidence
      (by have := D.le_innerLeft; omega) (by have := D.innerRight_le; omega)
    have hv := ih (by omega)
    rw [← D.clipped_left hR hhead] at hv
    have hW := Walk.core (R.clip a b D.left_le D.right_le hR) hv
    rw [D.clipped_copies hR hhead htail, D.clipped_right hR htail] at hW
    exact hW

end Frame

end StarHeight.Powers
