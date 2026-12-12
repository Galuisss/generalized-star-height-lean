module

public import StarHeight.StageStep

/-! The group length is shared by every packet code in one induction step. -/

@[expose] public section
open List Filter
namespace StarHeight
universe u
variable {α A E : Type u} {n m R d b ℓ : ℕ}

structure Prepared (T : CountTower α R A) (f : E → List A) (b : ℕ) : Prop where
  valid : T.Valid b
  code : CodeMap f b
  avoid : ∀ e, ∀ z ∈ T.skippedReps, ¬ (T.wordRep (f e)).IsRotated z

def Packed (T : CountTower α R A) (f : E → List A) (m b : ℕ) : Prop :=
  Prepared T f b ∧ ∀ a, Prepared T (fun p => (packetLabels a m p).flatMap f) b

private theorem block_length (l : List (FullBlock E ℓ)) :
    (l.flatMap Subtype.val).length = l.length * ℓ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [flatMap_cons,length_append,a.property,ih,length_cons,Nat.succ_mul,Nat.add_comm]

theorem CodeMap.prepared {f : E → List A} {T : CountTower α R A}
    (hf : CodeMap f b) (ht : T.Valid b) (hd : T.depth ≤ d) (hm : 0 < m) :
    ∃ ℓ, 0 < ℓ ∧ Packed T (fun x : FullBlock E ℓ => x.val.flatMap f) m
      (stepBound m d b R) := by
  obtain ⟨ℓ,hℓ,hl,ha⟩ := hf.choose_blocks ht hd hm
  have hv := ht.mono (show b ≤ stepBound m d b R by unfold stepBound;omega)
  have hb : m*(ℓ*b) ≤ stepBound m d b R :=
    (Nat.mul_le_mul_left m (Nat.mul_le_mul_right b hl)).trans (Nat.le_add_left _ _)
  have hs : ℓ*b ≤ stepBound m d b R := (Nat.le_mul_of_pos_left _ hm).trans hb
  have hg := hf.combine (CodeMap.blocks (E := E) hℓ)
  refine ⟨ℓ,hℓ,⟨hv,hg.mono hs,?_⟩,fun a => ⟨hv,(hg.combine (.packets a hm)).mono hb,?_⟩⟩
  · intro e
    exact ha e.val (fun h => by have := e.property; simp [h] at this;omega)
      (dvd_of_eq e.property.symm)
  · intro p
    have hlen := block_length (packetLabels a m p)
    have hp := packetLabels_nonempty a hm p
    have hne : (packetLabels a m p).flatMap Subtype.val ≠ [] := by
      intro he
      rw [he,length_nil] at hlen
      exact (Nat.mul_pos (length_pos_of_ne_nil hp) hℓ).ne hlen
    have hdiv : ℓ ∣ ((packetLabels a m p).flatMap Subtype.val).length :=
      hlen.symm ▸ dvd_mul_left _ _
    simpa only [List.flatMap_assoc] using ha _ hne hdiv

def Step (α : Type u) (n m : ℕ) : Prop :=
  ∀ {A E : Type u} [Finite E] [DecidableEq E] {R d b : ℕ},
    Enough α n m R d b → ∀ (T : CountTower α R A), T.depth ≤ d →
    ∀ f : E → List A, Packed T f m b → OrdinaryCountsBelow (n+1) m (fun a => T.expands (f a))

theorem UniformStage.succ [Finite α] (hm : 0 < m)
    (ih : UniformStage α n m) (step : Step α n m) : UniformStage α (n+1) m := by
  have : NeZero m := ⟨hm.ne'⟩
  intro d g hg
  filter_upwards [eventually_enough ih d g hg,CountTower.eventually_sync (α := α) d hg hg]
    with t hen hsy
  intro A E _ _ T hd ht f hf v hv
  obtain ⟨ℓ,hℓ,hp⟩ := hf.prepared ht hd hm
  exact hf.block_transfer (hsy T hd ht).1 hℓ v
    (fun p hlen => step hen T hd _ hp p (hlen.trans_lt hv))

theorem positionCounts_of_steps [Finite α]
    (h : ∀ n m, 0 < m → 2 ≤ n → Step α n m) : PositionCounts α := by
  apply Stage.positionCounts
  intro m hm n
  induction n with
  | zero => exact uniform_low hm (by decide)
  | succ n ih =>
    by_cases hn : 2 ≤ n
    · exact ih.succ hm (h n m hm hn)
    · exact uniform_low hm (by omega)

end StarHeight
