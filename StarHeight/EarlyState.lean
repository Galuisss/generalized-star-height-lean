module

public import StarHeight.EpisodeTuple
public import StarHeight.EpisodeOuter
public import StarHeight.Assembly

/-! Sections 7–8. An early certificate evaluated after a chain of insertions.
The two physical tests keep their original inspection boundaries. -/

@[expose] public section

open OAI.GeneralizedStarHeight SplitMetadata ObservedInner WordIntervals RightRegular
namespace StarHeight.EarlyState
open EpisodeTuple

variable {α M U K : Type*} [Monoid M] [Field K] [AddCommGroup U] [Module K U] {g : ℕ}

abbrev Shift (M U K : Type*) [Field K] [AddCommGroup U] [Module K U] (g : ℕ) :=
  (M → (U →ₗ[K] U)) → (Fin g → M) → U

theorem tables [Fintype M] [Fintype U] [Fintype K] :
    ∃ g : ℕ, 1 ≤ g ∧ ∃ β : Shift M U K g,
      ∀ ψ, ShiftTableProperty g (table ψ) (β ψ) := by
  classical
  obtain ⟨g,hg,h⟩ := exists_shift_table (A := M) (K := K) (S := U)
  choose β hβ using fun ψ => h (table ψ)
  exact ⟨g,hg,β,hβ⟩

variable (T : FreeMonoid α →* M) (β : Shift M U K g)
    (a : Kind M U K g) (f : ℤ → α) (b : Fin (g+1) → ℤ) (s t : ℤ)

theorem extend_prefix (hp : Prefix T β a f (fun i => s + b i)) :
    Prefix T β a f (extendedBoundary b s t a.j) := by
  refine ⟨?_,hp.certificate⟩
  intro i hi
  exact (tuple_before T f b s t hi).trans (hp.earlier i hi)

theorem extend_suffix (ψ : M → U →ₗ[K] U)
    (hq : Suffix T a f (fun i => s + t + b i) ψ) :
    Suffix T a f (extendedBoundary b s t a.j) ψ := by
  refine ⟨?_,hq.hypothetical_eq⟩
  intro i hi
  exact (tuple_after T f b s t hi).trans (hq.later i hi)

theorem true_pair (ψ : M → U →ₗ[K] U) (tail : U →ₗ[K] U)
    (hm : Monotone b) (h₀ : b 0 = 0) (ht : 0 ≤ t)
    (hp : Prefix T β a f (fun i => s + b i))
    (hq : Suffix T a f (fun i => s + t + b i) ψ) :
    tail (ψ (product T f s (s + t + b (Fin.last g))) a.input) +
      tail (β ψ (extendedTuple T f b s t a.j)) = tail a.output := by
  have hh : table ψ (extendedTuple T f b s t a.j) a.input +
      β ψ (extendedTuple T f b s t a.j) = a.output :=
    pair_sound T β (extend_prefix T β a f b s t hp) (extend_suffix T a f b s t ψ hq)
  rw [table,extendedTuple_product T f b hm s t ht,h₀,add_zero] at hh
  exact (map_add tail _ _).symm.trans (congrArg tail hh)

/-- The correction at a contact is chosen before checking the certificate.
Specialization at the sending input also works for singular linear maps. -/
theorem contact (front tail : U →ₗ[K] U) (input received : U) :
    tail (front input) + tail (received - front input) = tail received := by
  rw [← map_add,add_sub_cancel]

theorem competing (act : U →ₗ[K] U) (input received : U) :
    act input + (received - act input) = received := by abel

variable [Fintype M]

abbrev Space (M : Type*) := V M × ZMod 2

noncomputable def L (c : M) : Space M →ₗ[ZMod 2] Space M :=
  OAI.GeneralizedStarHeight.Homogenization.lift (action M c) 0

noncomputable def shear (d : V M) : Space M →ₗ[ZMod 2] Space M :=
  OAI.GeneralizedStarHeight.Homogenization.lift LinearMap.id d

@[simp] theorem L_apply (c : M) (x : Space M) : L c x = (action M c x.1,x.2) := by
  simp [L,OAI.GeneralizedStarHeight.Homogenization.lift]

omit [Monoid M] [Fintype M] in
@[simp] theorem shear_apply (d : V M) (x : Space M) :
    shear d x = (x.1 + x.2 • d,x.2) := rfl

theorem L_append (c e : M) (x : Space M) : L e (L c x) = L (c*e) x := by
  simp [action_mul]

theorem L_transport (c : M) (d : V M) (x : Space M) :
    L c (shear d x) = shear (action M c d) (L c x) := by
  simp

/-- Moving a correction from the cut to the common endpoint. -/
theorem corrected (a b c : M) (σ : V M) (x : Space M) :
    L c (shear (action M b σ) (L (a*b) x)) =
      OAI.GeneralizedStarHeight.Homogenization.lift (action M (a*b*c)) (action M (b*c) σ) x := by
  rw [L_transport,L_append]
  simp [OAI.GeneralizedStarHeight.Homogenization.lift,action_mul]

/-- Factor a common final shear out of a certificate. -/
theorem common_tail (a c : M) (σ ρ : V M) (x : Space M) :
    L c (shear ρ (shear (σ-ρ) (L a x))) = L c (shear σ (L a x)) := by
  simp [smul_sub,sub_add_cancel,add_assoc]

theorem blocks (c : M) (i j : ℕ) (hi : Fintype.card M ≤ i)
    (ρ : V M) (x : Space M) :
    L (c^(i+j*(Fintype.card M).factorial)) (shear ρ x) = L (c^i) (shear ρ x) := by
  rw [FiniteMonoidPeriod.pow_factorial _ hi j]

end StarHeight.EarlyState
