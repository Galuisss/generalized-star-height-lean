module

public import StarHeight.NormalForm
public import OAI.Computability.StarHeight.RegularLanguages

/-! Regularity of stars and the forward implication of Corollary 12.1. -/

@[expose] public section

open scoped Computability
open OAI.GeneralizedStarHeight.FiniteRecognition

namespace StarHeight
variable {α : Type*} {L : Language α}

private theorem star_split {x y : List α} (h : x ++ y ∈ L∗) :
    (x ∈ L∗ ∧ y ∈ L∗) ∨ ∃ u v, x = u ++ v ∧ u ∈ L∗ ∧ y ∈ L.leftQuotient v * L∗ := by
  obtain ⟨pieces, heq, hall⟩ := Language.mem_kstar.mp h
  clear h
  induction pieces generalizing x with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp heq
    exact .inl ⟨Language.nil_mem_kstar _, Language.nil_mem_kstar _⟩
  | cons a ps ih =>
    have ha := hall a (by simp)
    have hp : ∀ b ∈ ps, b ∈ L := fun b hb => hall b (List.mem_cons_of_mem _ hb)
    rw [List.flatten_cons] at heq
    rcases List.append_eq_append_iff.mp heq.symm with ⟨v,hx,hps⟩ | ⟨v,ha',hy⟩
    · rcases ih hps.symm hp with ⟨hv,hy⟩ | ⟨u,t,hv,hu,hy⟩
      · exact .inl ⟨hx.symm ▸ (mul_kstar_le_kstar : L * L∗ ≤ L∗) (Language.append_mem_mul ha hv),hy⟩
      · exact .inr ⟨a ++ u,t,by simp [hx,hv],(mul_kstar_le_kstar : L * L∗ ≤ L∗)
          (Language.append_mem_mul ha hu),hy⟩
    · refine .inr ⟨[],x,rfl,Language.nil_mem_kstar _,Language.mem_mul.mpr
        ⟨v,?_,ps.flatten,Language.join_mem_kstar hp,hy.symm⟩⟩
      exact Language.mem_leftQuotient _ _ |>.mpr (ha' ▸ ha)

theorem regular_kstar (hL : L.IsRegular) : L∗.IsRegular := by
  let combine (b : Prop) (s : Set (Language α)) : Language α :=
    {y | (b ∧ y ∈ L∗) ∨ ∃ r ∈ s, y ∈ r * L∗}
  apply Language.IsRegular.of_finite_range_leftQuotient
  apply ((Set.finite_univ (α := Prop)).image2 combine
    hL.finite_range_leftQuotient.powerset).subset
  rintro _ ⟨x,rfl⟩
  let s : Set (Language α) := {r | ∃ u v, x = u ++ v ∧ u ∈ L∗ ∧ r = L.leftQuotient v}
  refine ⟨x ∈ L∗,Set.mem_univ _,s,?_,?_⟩
  · rintro _ ⟨u,v,_,_,rfl⟩
    exact ⟨v,rfl⟩
  · ext y
    change ((x ∈ L∗ ∧ y ∈ L∗) ∨ ∃ r ∈ s, y ∈ r * L∗) ↔ x ++ y ∈ L∗
    constructor
    · rintro (⟨hx,hy⟩ | ⟨_,⟨u,v,rfl,hu,rfl⟩,hy⟩)
      · exact (kstar_mul_kstar L) ▸ Language.append_mem_mul hx hy
      · obtain ⟨a,ha,b,hb,rfl⟩ := Language.mem_mul.mp hy
        have h : (v ++ a) ++ b ∈ L∗ := (mul_kstar_le_kstar : L * L∗ ≤ L∗)
          (Language.append_mem_mul ((Language.mem_leftQuotient v a).mp ha) hb)
        rw [List.append_assoc, ← List.append_assoc v]
        exact (kstar_mul_kstar L) ▸ Language.append_mem_mul hu h
    · intro h
      rcases star_split h with h | ⟨u,v,hx,hu,hy⟩
      · exact .inl h
      · exact .inr ⟨_,⟨u,v,hx,hu,rfl⟩,hy⟩

theorem AtMost.regular {n : ℕ} (h : AtMost n L) : L.IsRegular := by
  obtain ⟨e,rfl,he⟩ := h
  clear he
  induction e with
  | zero => exact regular_finite fin_zero
  | one => exact regular_finite fin_one
  | letter a => exact regular_singleton [a]
  | union _ _ h k => exact h.add k
  | concat _ _ h k => exact regular_mul h k
  | compl _ h => exact h.compl
  | star _ h => exact regular_kstar h

def HeightOne (α : Type*) : Prop := ∀ L : Language α, L.IsRegular → AtMost 1 L
def HeightOneTests (α : Type*) : Prop := ∀ K : Language α, SharedBase K → AtMost 1 K∗

theorem HeightOne.tests (h : HeightOne α) : HeightOneTests α :=
  fun _ hK => h _ (regular_kstar hK.toB₃.atMost.regular)

theorem HeightOneTests.apply (h : HeightOneTests α) (hf : SharedForm L) : AtMost 1 L :=
  hf.atMost (fun hK => h _ hK)

end StarHeight
