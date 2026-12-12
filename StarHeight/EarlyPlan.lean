module

public import StarHeight.HeadBands
public import StarHeight.EarlyEnds

/-! Early slots, head selection and computation of the restart base. -/

@[expose] public section
namespace StarHeight.EarlyPlan
open EpisodeCompetition EpisodeTerminal EarlyState
open OAI.GeneralizedStarHeight LocalMarkers SplitMetadata StreamShift
open scoped Classical

abbrev Key (M : Type*) (g : ℕ) := Kind M (Space M) (ZMod 2) g

abbrev Label (M : Type*) (g K : ℕ) :=
  Bool × Key M g × Fin 3 × Bool × Fin (4*K+1)

abbrev Slot (M : Type*) (g K r : ℕ) := Label M g K × Priority K r

variable {α W M : Type*} [AddCommGroup W] [Fintype M] {g K r : ℕ}

structure Scheme (α M : Type*) [Fintype M] (g K r : ℕ) where
  C : Compact (Label M g K) K r
  move : Slot M g K r → ℤ
  band : Fin 3 → Band α
  H : ℤ
  nonneg : 0 ≤ H
  diameter : ∀ i ∈ C.slots move, ∀ j ∈ C.slots move, |i-j| ≤ H

namespace Scheme
variable (S : Scheme α M g K r) (A : Parameters α W)

noncomputable def positions := S.C.slots S.move

noncomputable def position (i : Slot M g K r) := S.C.place S.move i

noncomputable def label (p : ℤ) (hp : p ∈ S.positions) : Label M g K :=
  (Set.mem_toFinset.mp hp).choose.1

theorem mem (i : Slot M g K r) : S.position i ∈ S.positions :=
  Set.mem_toFinset.mpr ⟨i,rfl⟩

theorem label_pos (i : Slot M g K r) :
    S.label (S.position i) (S.mem i) = i.1 := by
  exact congrArg Prod.fst (S.C.place_injective S.move (Set.mem_toFinset.mp (S.mem i)).choose_spec)

def allowed (b : Bool) (p : ℤ) : Prop := ∃ hp, (S.label p hp).1 = b

theorem disjoint (b : Bool) (p : ℤ) (h : S.allowed b p) : ¬S.allowed (!b) p := by
  obtain ⟨hp,hp'⟩ := h
  rintro ⟨_,h'⟩
  have := hp'.symm.trans h'
  cases b <;> contradiction

noncomputable def reference (f : ℤ → α) (p t : ℤ) : ℤ :=
  if h : p ∈ S.positions then
    let r := (S.label p h).2.2
    (S.band r.1).read S.H f t r.2.1
  else t

noncomputable def first (f : ℤ → α) :=
  S.C.scored S.move (A.headFault f) (S.allowed false) (S.reference f)

noncomputable def terminal := A.withContacts S.positions (S.first A)

noncomputable def contact (f : ℤ → α) (s : ℤ) :=
  selectedContact S.positions (S.first A f) s

theorem contact_value (f : ℤ → α) (s : ℤ) :
    (S.terminal A).contactBase f s = (S.contact A f s).map (fun q => A.headBase f q.2) := rfl

theorem terminal_bounds (h : A.Bounds) (hle : S.H ≤ A.scale.width) :
    (S.terminal A).Bounds :=
  A.withContacts_bounds h _ _ (fun i hi j hj => (S.diameter i hi j hj).trans hle)

theorem terminal_fault (f : ℤ → α) (s : ℤ) :
    (S.terminal A).headFault f s ↔ A.headFault f s := Iff.rfl

theorem first_compare {f f' : ℤ → α} {s a : ℤ}
    (hh : ∀ t, |t-s| ≤ 2*S.H → (A.headFault f t ↔ A.headFault f' (t+a)))
    (hr : ∀ i t j, |t-s| ≤ 2*S.H →
      (S.band i).read S.H f' (t+a) j = (S.band i).read S.H f t j + a) :
    Compare (S.first A f) (S.first A f') S.positions s a S.H := by
  refine ⟨S.nonneg,S.diameter,hh,rfl,fun _ _ _ _ => Iff.rfl,?_⟩
  intro k t ht hk _
  have he : S.reference f' (k-t) (t+a) = S.reference f (k-t) t + a := by
    simp only [reference,dite_eq_left hk,hr _ _ _ ht]
  simp only [first,Compact.scored,add_sub_add_right_eq_sub,he]

theorem contact_compare {f f' : ℤ → α} {s a : ℤ}
    (hc : Compare (S.first A f) (S.first A f') S.positions s a S.H)
    (hb : ∀ t, |t-s| ≤ S.H → A.headBase f' (t+a) = A.headBase f t + a) :
    (S.terminal A).contactBase f' (s+a) =
      ((S.terminal A).contactBase f s).map (·+a) := by
  rw [contact_value,contact_value,contact,contact,hc.contact (S.C.placed_four S.move)]
  cases h : selectedContact S.positions (S.first A f) s with
  | none => rfl
  | some q =>
    obtain ⟨hk,hq⟩ := selectedContact_some h
    have := S.diameter _ hk _ hq.passes.offset
    rw [show q.1-s-(q.1-q.2) = q.2-s by ring] at this
    exact congrArg some (hb _ this)

theorem contact_translate (f : ℤ → α) (s a : ℤ)
    (hnorm : ∀ v s a, A.normalize (shift v a) (s+a) = A.normalize v s+a)
    (hlocal : ∀ t, A.localFault (shift f a) (t+a) ↔ A.localFault f t) :
    (S.terminal A).contactBase (shift f a) (s+a) =
      ((S.terminal A).contactBase f s).map (·+a) :=
  S.contact_compare A (S.first_compare A
    (fun t _ => (A.head_shift_local f t a hlocal).symm)
    (fun i t j _ => (S.band i).read_translate S.H f t a j))
    (fun t _ => A.headBase_translate f t a hnorm)

structure Visible (s l b : ℤ) : Prop where
  searches : ∀ t, |t-s| ≤ 2*S.H → ∀ v, |v| ≤ A.span → A.searches.Visible l b (A.center t+v)
  band : ∀ i t, |t-s| ≤ 2*S.H → (S.band i).Visible S.H t l b
  aux_left : ∀ t, |t-s| ≤ S.H →
    l ≤ A.center t - (A.searches.d + (A.searches.B-1)*A.searches.S) + A.auxiliary
  aux_right : ∀ t, |t-s| ≤ S.H →
    A.center t + (A.searches.d + (A.searches.B-1)*A.searches.S) + A.auxiliary + A.adjustLength ≤ b

theorem contact_congr {f f' : ℤ → α} {s l b : ℤ}
    (hv : S.Visible A s l b) (hspan : 0 ≤ A.span) (he : AgreesOn f f' l b)
    (hl : ∀ t, |t-s| ≤ 2*S.H → (A.localFault f (t+A.lag) ↔ A.localFault f' (t+A.lag))) :
    (S.terminal A).contactBase f s = (S.terminal A).contactBase f' s := by
  have hc : Compare (S.first A f) (S.first A f') S.positions s 0 S.H := by
    apply S.first_compare
    · intro t ht
      rw [add_zero]
      exact A.headFault_congr hspan (hv.searches t ht) he (hl t ht)
    · intro i t j ht
      rw [add_zero,add_zero]
      exact ((S.band i).read_congr _ S.nonneg (hv.band i t ht) he j).symm
  have hh := S.contact_compare A hc (by
    intro t ht
    have hs := hv.searches t (ht.trans (by have := S.nonneg;omega)) 0 (by simpa)
    rw [add_zero] at hs
    rw [add_zero,add_zero]
    exact (A.headBase_congr he hs (hv.aux_left t ht) (hv.aux_right t ht)).symm)
  simpa using hh.symm

end Scheme
end StarHeight.EarlyPlan
