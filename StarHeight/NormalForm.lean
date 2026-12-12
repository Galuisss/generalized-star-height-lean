module

public import StarHeight.Basic

/-! The two normal forms in Theorem 1.2 and Corollary 12.1. -/

@[expose] public section

open scoped Computability
namespace StarHeight
variable {α : Type*}

abbrev FinLang (L : Language α) : Prop := Set.Finite (L : Set (List α))

variable {L R A B D F : Language α}

theorem fin_zero : FinLang (0 : Language α) := Set.finite_empty
theorem fin_one : FinLang (1 : Language α) := Set.finite_singleton []
theorem fin_singleton (w : List α) : FinLang ({w} : Language α) := Set.finite_singleton w
theorem FinLang.mul (hL : FinLang L) (hR : FinLang R) : FinLang (L * R) :=
  hL.image2 (· ++ ·) hR

/-- The finite sides may be empty. -/
def Sandwich (L : Language α) : Prop :=
  ∃ A F B : Language α, FinLang A ∧ FinLang F ∧ FinLang B ∧ L = A * F∗ * B

/-- A finite union of intersections of at most three sandwiches.
Repeated factors allow one or two tests. -/
inductive B₃ : Language α → Prop
  | zero : B₃ 0
  | triple {X Y Z} : Sandwich X → Sandwich Y → Sandwich Z → B₃ (X ⊓ Y ⊓ Z)
  | add {X Y} : B₃ X → B₃ Y → B₃ (X + Y)

/-- Boolean and concatenation closure of finite languages and stars with a specified base. -/
inductive Generated (C : Language α → Prop) : Language α → Prop
  | finite {X} : FinLang X → Generated C X
  | star {X} : C X → Generated C X∗
  | add {X Y} : Generated C X → Generated C Y → Generated C (X + Y)
  | mul {X Y} : Generated C X → Generated C Y → Generated C (X * Y)
  | compl {X} : Generated C X → Generated C Xᶜ

abbrev NormalForm (L : Language α) : Prop := Generated B₃ L

/-- All terms in a single union use the same D and F. -/
inductive Test (D F : Language α) : Language α → Prop
  | finite {X} : FinLang X → Test D F X
  | term (u v : List α) {A B A' B' : Language α} :
      FinLang A → FinLang B → FinLang A' → FinLang B' →
      Test D F ({u} * (D∗ ⊓ (A * F∗ * B) ⊓ (A' * F∗ * B')) * {v})
  | add {X Y} : Test D F X → Test D F Y → Test D F (X + Y)

def SharedBase (L : Language α) : Prop :=
  ∃ D F, FinLang D ∧ IsPrefixCode D ∧ FinLang F ∧ Test D F L

abbrev SharedForm (L : Language α) : Prop := Generated SharedBase L

theorem Sandwich.atMost (h : Sandwich L) : AtMost 1 L := by
  obtain ⟨A,F,B,hA,hF,hB,rfl⟩ := h
  exact ((AtMost.finite hA).mul (AtMost.finite hF).kstar).mul (AtMost.finite hB)

theorem B₃.atMost (h : B₃ L) : AtMost 1 L := by
  induction h with
  | zero => exact .zero
  | triple hx hy hz => exact (hx.atMost.inf hy.atMost).inf hz.atMost
  | add _ _ h k => exact h.add k

namespace Generated

variable {C C' : Language α → Prop}

theorem inf (h : Generated C L) (k : Generated C R) : Generated C (L ⊓ R) := by
  simpa only [compl_sup, compl_compl] using
    (show Generated C (Lᶜ ⊔ Rᶜ)ᶜ from (h.compl.add k.compl).compl)

theorem iSup {ι : Type*} [Finite ι] {f : ι → Language α} (h : ∀ i, Generated C (f i)) :
    Generated C (⨆ i, f i) := union_induction f (.finite fin_zero) add h

theorem map (h : Generated C L) (k : ∀ {X}, C X → C' X) : Generated C' L := by
  induction h with
  | finite h => exact .finite h
  | star h => exact .star (k h)
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k
  | compl _ h => exact h.compl

theorem atMost {n : ℕ} (h : Generated C L) (k : ∀ {X}, C X → AtMost n X∗) :
    AtMost n L := by
  induction h with
  | finite h => exact .finite h
  | star h => exact k h
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k
  | compl _ h => exact h.compl

end Generated

theorem NormalForm.height_two (h : NormalForm L) : AtMost 2 L :=
  h.atMost fun hX => (B₃.atMost hX).kstar

theorem Sandwich.context (h : Sandwich L) (u v : List α) : Sandwich ({u} * L * {v}) := by
  obtain ⟨A,F,B,hA,hF,hB,rfl⟩ := h
  exact ⟨{u} * A,F,B * {v},(fin_singleton u).mul hA,hF,hB.mul (fin_singleton v),
    by simp only [mul_assoc]⟩

theorem context_inf (u v : List α) (L R : Language α) :
    {u} * (L ⊓ R) * {v} = ({u} * L * {v}) ⊓ ({u} * R * {v}) := by
  have ctx (X : Language α) (w : List α) :
      w ∈ {u} * X * {v} ↔ ∃ x ∈ X, u ++ x ++ v = w := by
    simp only [Language.mem_mul]
    constructor
    · rintro ⟨_,⟨_,(rfl : _ = u),x,hx,rfl⟩,_,(rfl : _ = v),rfl⟩
      exact ⟨x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨_,rfl,_,hx,rfl⟩,_,rfl,rfl⟩
  ext w
  simp only [Language.mem_inf, ctx]
  constructor
  · rintro ⟨x,⟨hl,hr⟩,rfl⟩
    exact ⟨⟨x,hl,rfl⟩,x,hr,rfl⟩
  · rintro ⟨⟨x,hl,rfl⟩,y,hr,he⟩
    have : y = x := List.append_cancel_left (List.append_cancel_right he)
    exact ⟨x,⟨hl,this ▸ hr⟩,rfl⟩

theorem B₃.single (h : Sandwich L) : B₃ L := by simpa using B₃.triple h h h

theorem B₃.finite (h : FinLang L) : B₃ L :=
  .single ⟨L,0,1,h,fin_zero,fin_one,by simp⟩

theorem Test.toB₃ (h : Test D F L) (hD : FinLang D) (hF : FinLang F) : B₃ L := by
  induction h with
  | finite h => exact .finite h
  | @term u v A B A' B' hA hB hA' hB' =>
    rw [context_inf, context_inf]
    have hd : Sandwich D∗ := ⟨1,D,1,fin_one,hD,fin_one,by simp⟩
    have hx : Sandwich (A * F∗ * B) := ⟨A,F,B,hA,hF,hB,rfl⟩
    have hy : Sandwich (A' * F∗ * B') := ⟨A',F,B',hA',hF,hB',rfl⟩
    exact .triple (hd.context u v) (hx.context u v) (hy.context u v)
  | add _ _ h k => exact h.add k

theorem SharedBase.toB₃ (h : SharedBase L) : B₃ L := by
  obtain ⟨_,_,hD,_,hF,h⟩ := h
  exact h.toB₃ hD hF

theorem SharedForm.normal (h : SharedForm L) : NormalForm L := h.map SharedBase.toB₃

theorem SharedBase.finite (h : FinLang L) : SharedBase L :=
  ⟨0,0,fin_zero,⟨id,fun he _ _ => False.elim he⟩,fin_zero,.finite h⟩

theorem Test.iSup {ι : Type*} [Finite ι] {f : ι → Language α} (h : ∀ i, Test D F (f i)) :
    Test D F (⨆ i, f i) := union_induction f (.finite fin_zero) Test.add h

theorem Test.context (h : Test D F L) (hA : FinLang A) (hB : FinLang B) :
    Test D F (A * L * B) := by
  have : Finite {w : List α // w ∈ A} := hA.to_subtype
  have : Finite {w : List α // w ∈ B} := hB.to_subtype
  rw [← iSup_singleton A, ← iSup_singleton B, Language.iSup_mul, Language.iSup_mul]
  apply Test.iSup
  intro u
  rw [Language.mul_iSup]
  apply Test.iSup
  intro v
  induction h with
  | finite h => exact .finite (((fin_singleton _).mul h).mul (fin_singleton _))
  | term a b hA hB hA' hB' =>
    rw [← mul_assoc, ← mul_assoc, singleton_mul, mul_assoc _ ({b} : Language α), singleton_mul]
    exact
      Test.term (D := D) (F := F) (u.val ++ a) (b ++ v.val) hA hB hA' hB'
  | add _ _ h k => rw [mul_add, add_mul]; exact .add h k

end StarHeight
