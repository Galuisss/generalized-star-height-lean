module

public import StarHeight.FrontJoin
public import StarHeight.DeepProgramRecord
public import StarHeight.EpisodeEarlyProgram

/-! Section 9. The finite alphabet of deep messages is fixed before
choosing the clock, the terminal templates and the physical offsets. -/

@[expose] public section
namespace StarHeight.EarlyPlan

open OAI.GeneralizedStarHeight WordIntervals RightRegular
open EarlyState DeepHead DeepFilter
open scoped Classical

instance : Fintype DeepHead.Row :=
  ⟨{.plain,.unmarked,.marked},by intro x; cases x <;> simp⟩

noncomputable section

/-- The vector and product are both transported to the point forty
rounding widths beyond the base. The record is transported to the cut. -/
structure Message (M X : Type*) (g K r h : ℕ) where
  row : DeepHead.Row
  middle : Bool
  displacement : Fin (2*h+1)
  marker : Fin (2^r)
  phaseClass : Fin (2^r)
  standard : Bool
  wrapped : Bool
  head : X
  state : Space M
  effective : M
  record : Memory M g K r


namespace Message
variable {M X ι : Type*} {g K r h : ℕ}

instance [Fintype M] [Fintype X] : Fintype (Message M X g K r h) := by
  apply Fintype.ofInjective (fun m : Message M X g K r h =>
    (m.row,m.middle,m.displacement,m.marker,m.phaseClass,m.standard,m.wrapped,m.head,m.state,m.effective,m.record))
  intro m n he
  cases m
  cases n
  simpa only [Prod.mk.injEq,Message.mk.injEq] using he

def delta (m : Message M X g K r h) := (m.displacement.val:ℤ)-h

def correction (m : Message M X g K r h) :=
  if m.row = .unmarked then m.delta else 0

def fields (tag : ι → Message M X g K r h) (offset : ι → ℤ) : Positions ι where
  offset := offset
  clockCorrection i := (tag i).correction
  roundShift i := (tag i).delta
  roundResidue i := (tag i).marker.val
  row i := (tag i).row
  middle i := (tag i).middle

noncomputable def repeated [Fintype M] [Fintype X] (copies : ℕ) :=
  (Fintype.equivFin (Message M X g K r h × Fin copies)).symm

theorem copies [Fintype M] [Fintype X] (count : ℕ) (m : Message M X g K r h) :
    ∃ L : Finset (Fin (Fintype.card (Message M X g K r h × Fin count))),
      L.card = count ∧ ∀ i ∈ L, (repeated count i).1 = m := by
  let e := Fintype.equivFin (Message M X g K r h × Fin count)
  refine ⟨Finset.univ.image (fun i => e (m,i)),?_,?_⟩
  · rw [Finset.card_image_of_injective _ (fun _ _ he => congrArg Prod.snd (e.injective he))]
    simp
  intro i hi
  obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hi
  exact congrArg Prod.fst (e.symm_apply_apply _)

theorem delta_bound (m : Message M X g K r h) : |m.delta| ≤ h := by
  unfold delta
  exact abs_le.mpr ⟨by omega,by omega⟩

theorem correction_bound (m : Message M X g K r h) : |m.correction| ≤ h := by
  unfold correction
  split
  · exact m.delta_bound
  · simp

end Message

namespace Program

variable {α W M : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N : ℕ}
  (P : Program α W M g K r d N)

noncomputable def pivot (f v : ℤ → α) (s : ℤ) :=
  (DeepHead.data P.E f v s (P.contactOrigin f s)).base

noncomputable def point (f v : ℤ → α) (s : ℤ) :=
  P.pivot f v s + 40*P.E.scale.width

noncomputable def through (f v : ℤ → α) (s : ℤ) (m : Memory M g K r) :=
  (List.ofFn (P.tuple f s m)).prod * product P.T f (s+P.I) (P.point f v s)

/-- Sending a contact adds its entire correction before the common tail. -/
noncomputable def sendState (front : (ℤ → α) → ℤ → ℤ → M → EndMap M)
    (f v : ℤ → α) (s : ℤ) (x : Space M) (m : Memory M g K r) : Space M :=
  match P.S.contact P.A f s with
  | none => L (product P.T f s (P.point f v s)) x
  | some (k,t) =>
    front f s t (product P.T f s (s+P.I)) x +
      (P.S.output (k-t) - front f s t (List.ofFn (P.tuple f s m)).prod (P.S.input (k-s)))

/-- The optional pair is expressed relative to the head and the selected
origin, respectively. -/
noncomputable def subtractAt (m : M) (pair : Option (ℤ × ℤ)) : Space M :=
  match pair with
  | none => 0
  | some (p,p') => P.S.output p' - L m (P.S.input p)

theorem subtract_eq {f : ℤ → α} {s : ℤ} (hs : ¬P.S.eligible P.A f s)
    (hlin : ∀ m x, (P.F f s).apply m x =
      L (m * product P.T f (s+P.I) (P.run.next f s)) x)
    (htail : ∀ k t, P.S.target P.A f (P.middle f) s = some (k,t) →
      (P.F f t).tail = LinearMap.id)
    (v : Fin g → M) :
    P.S.correction P.A f (P.middle f) (P.F f) P.β s v =
      P.subtractAt ((List.ofFn v).prod * product P.T f (s+P.I) (P.run.next f s))
        ((P.S.target P.A f (P.middle f) s).map (fun z => (z.1-s,z.1-z.2))) := by
  rw [Scheme.correction,ite_eq_right hs]
  cases ht : P.S.target P.A f (P.middle f) s with
  | none => rfl
  | some z =>
    obtain ⟨k,t⟩ := z
    simp only [htail k t ht]
    simp only [LinearMap.id_apply,hlin,Option.map_some,subtractAt]

end Program
end
end StarHeight.EarlyPlan
