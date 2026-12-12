module

public import StarHeight.Program
public import StarHeight.DeepProducts

@[expose] public section

namespace StarHeight.Record

open OAI.GeneralizedStarHeight WordIntervals
open scoped Classical

variable {α P M : Type*} {g : ℕ} [Monoid M]

/-- On a pure bridge, advance an existing record by multiplying its running
products and discarding offsets that fail the next prefix check. -/
noncomputable def pass (S : Set P) (a : M) (r : Option (Record P M g)) : Option (Record P M g) :=
  r.bind (fun m => (m.intersect S a).retain)

theorem pass_empty (a : M) (r : Option (Record P M g)) : pass ∅ a r = none := by
  cases r <;> simp [pass, intersect, retain]

theorem retain_pass (S : Set P) (a : M) (r : Record P M g) :
    pass S a r.retain = (r.intersect S a).retain := by
  by_cases hr : r.slots.Nonempty
  · have h : r.retain = some r := ite_eq_left hr
    rw [h]
    rfl
  · have h : r.retain = none := ite_eq_right hr
    have hh : ¬ (r.intersect S a).slots.Nonempty := fun ⟨p,hp⟩ => hr ⟨p,hp.1⟩
    have he : (r.intersect S a).retain = none := ite_eq_right hh
    rw [h, he]
    rfl

private theorem intersect_intersect (S T : Set P) (a b : M) (r : Record P M g) :
    (r.intersect S a).intersect T b = r.intersect (S ∩ T) (a*b) := by
  simp only [intersect, Set.inter_assoc, mul_assoc]

theorem pass_pass (S T : Set P) (a b : M) (r : Option (Record P M g)) :
    pass T b (pass S a r) = pass (S ∩ T) (a * b) r := by
  cases r with
  | none => rfl
  | some r =>
    change pass T b (r.intersect S a).retain = (r.intersect (S ∩ T) (a*b)).retain
    rw [retain_pass, intersect_intersect]

theorem pass_univ_one (r : Option (Record P M g))
    (h : ∀ m, r = some m → m.slots.Nonempty) : pass Set.univ 1 r = r := by
  cases r with
  | none => rfl
  | some m =>
    have hm := h m rfl
    simp [pass, retain, intersect, hm]

variable (H : FreeMonoid α →* M) (f : ℤ → α) (β : Fin (g+1) → ℤ)

theorem pass_eq_advance {t u : ℤ} (S : Set P) (r : Option (Record P M g)) :
    advance H f β t u S true r = pass S (product H f t u) r := by cases r <;> rfl

/-- Opening or carrying a record up to the deep cut and testing the next
prefix there gives the record of the true next episode boundary. -/
theorem pass_advance {s k b : ℤ} (S T : Set P) (pure : Bool) (r : Option (Record P M g))
    (hsk : s ≤ k) (hkb : k ≤ b) (hk : ∀ i : Fin g, s + β i.castSucc ≤ k) :
    pass T (product H f k b) (advance H f β s k S pure r) =
      advance H f β s b (S ∩ T) pure r := by
  cases r with
  | none =>
    cases pure
    · simp only [advance, Bool.false_eq_true, ite_false, retain_pass,
        intersect_boundary H f β s k b S T hk hkb]
    · rfl
  | some r =>
    simp only [advance, retain_pass, intersect_intersect, ← product_append H f hsk hkb]

end StarHeight.Record
