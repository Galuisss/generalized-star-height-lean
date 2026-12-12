module

public import OAI.Computability.StarHeight.Episodes

/-! Generalized expressions on the original alphabet. -/

@[expose] public section

open scoped Computability
open List

namespace StarHeight

open OAI.GeneralizedStarHeight

variable {α : Type*}

def AtMost (n : ℕ) (L : Language α) : Prop := HasHeightAtMost L n

structure IsPrefixCode (P : Language α) : Prop where
  nonempty : [] ∉ P
  prefix_free : ∀ {u v : List α}, u ∈ P → v ∈ P → u <+: v → u = v

variable {L R : Language α} {n m : ℕ}

theorem IsPrefixCode.toOAI (h : IsPrefixCode L) : EpisodeAlgebra.PrefixCode L :=
  ⟨h.nonempty, fun _ hu _ hv => h.prefix_free hu hv⟩

/-- Finite unions can be assembled using only the empty language and binary union. -/
theorem union_induction {ι : Type*} [Finite ι] (f : ι → Language α)
    {C : Language α → Prop} (empty : C 0) (add : ∀ {L R}, C L → C R → C (L + R))
    (h : ∀ i, C (f i)) : C (⨆ i, f i) := by
  suffices ∀ s : Set ι, s.Finite → C (⨆ i ∈ s, f i) by
    simpa using this Set.univ (Set.finite_univ)
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using (show C (⊥ : Language α) from empty)
  | @insert i s _ _ ih =>
    rw [show (⨆ j ∈ insert i s, f j) = f i + (⨆ j ∈ s, f j) by
      ext x
      simp only [Language.mem_iSup, Language.mem_add, Set.mem_insert_iff]
      constructor
      · rintro ⟨j, rfl | hj, hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨j, hj, hx⟩
      · rintro (hx | ⟨j, hj, hx⟩)
        · exact ⟨i, Or.inl rfl, hx⟩
        · exact ⟨j, Or.inr hj, hx⟩]
    exact add (h i) ih

theorem singleton_mul (x y : List α) :
    ({x} : Language α) * {y} = {x ++ y} := by
  ext z
  rw [Language.mem_mul]
  change (∃ a, a = x ∧ ∃ b, b = y ∧ a ++ b = z) ↔ z = x ++ y
  simp [eq_comm]

theorem iSup_singleton (L : Language α) :
    (⨆ w : {u : List α // u ∈ L}, ({w.val} : Language α)) = L := by
  ext x
  rw [Language.mem_iSup]
  exact ⟨fun ⟨⟨w, hw⟩, (he : x = w)⟩ => he.symm ▸ hw, fun h => ⟨⟨x,h⟩,rfl⟩⟩

namespace AtMost

theorem mono (h : AtMost n L) (hm : n ≤ m) : AtMost m L := HasHeightAtMost.mono h hm

theorem zero : AtMost n (0 : Language α) := HasHeightAtMost.zero n

theorem one : AtMost n (1 : Language α) := HasHeightAtMost.one n

theorem letter (a : α) : AtMost n ({[a]} : Language α) := HasHeightAtMost.letter a n

theorem add (h : AtMost n L) (k : AtMost n R) : AtMost n (L + R) := HasHeightAtMost.union h k

theorem mul (h : AtMost n L) (k : AtMost n R) : AtMost n (L * R) := HasHeightAtMost.concat h k

theorem compl (h : AtMost n L) : AtMost n Lᶜ := HasHeightAtMost.compl h

theorem inf (h : AtMost n L) (k : AtMost n R) : AtMost n (L ⊓ R) := HasHeightAtMost.inter h k

theorem kstar (h : AtMost n L) : AtMost (n + 1) L∗ := by
  rw [Nat.add_comm]
  exact HasHeightAtMost.star h

theorem iSup {ι : Type*} [Finite ι] {f : ι → Language α} (h : ∀ i, AtMost n (f i)) :
    AtMost n (⨆ i, f i) := HasHeightAtMost.iSup f h

theorem singleton (x : List α) : AtMost n ({x} : Language α) := HasHeightAtMost.singleton x n

theorem finite (h : Set.Finite (L : Set (List α))) : AtMost n L := HasHeightAtMost.finite L h n

end AtMost
end StarHeight
