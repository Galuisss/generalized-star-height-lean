module

public import StarHeight.ParamsLegal

/-! Clock-safe adjustments at the first disagreement of two legal rotations. -/

@[expose] public section

open scoped BigOperators Classical
open OAI.GeneralizedStarHeight

namespace StarHeight.Params

private theorem early_forbidden_count (P : Finset ℤ) (K : ℕ) (u : ℤ) :
    ((Finset.univ : Finset (Fin (K + 1))).filter (fun b => u - (b.val : ℤ) ∈ P)).card ≤ P.card := by
  let S := (Finset.univ : Finset (Fin (K + 1))).filter (fun b => u - (b.val : ℤ) ∈ P)
  let f (b : Fin (K + 1)) := u - (b.val : ℤ)
  have hinj : Function.Injective f := by
    intro a b he
    apply Fin.ext
    dsimp [f] at he
    omega
  have hsub : S.image f ⊆ P := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hb).2
  rw [← Finset.card_image_of_injective S hinj]
  exact Finset.card_le_card hsub

private theorem deep_forbidden_count {I : Type*} (K : ℕ) (t ε : I → ℤ) (u D : ℤ)
    (hD : 0 ≤ D) (hε : ∀ i, |ε i| ≤ D)
    (hsep : ∀ i j, i ≠ j → 2 * (D + K) < |t i - t j|) :
    ((Finset.univ : Finset (Fin (K + 1))).filter
      (fun b => ∃ i, u - (b.val : ℤ) = t i ∨ u - (b.val : ℤ) = t i + ε i)).card ≤ 2 := by
  let S := (Finset.univ : Finset (Fin (K + 1))).filter
    (fun b => ∃ i, u - (b.val : ℤ) = t i ∨ u - (b.val : ℤ) = t i + ε i)
  have hbound (b : Fin (K + 1)) (i : I)
      (h : u - (b.val : ℤ) = t i ∨ u - (b.val : ℤ) = t i + ε i) :
      |u - t i| ≤ D + K := by
    have hb : (0 : ℤ) ≤ b.val := by positivity
    have hb' : (b.val : ℤ) ≤ K := by exact_mod_cast Nat.le_of_lt_succ b.isLt
    have he := abs_le.mp (hε i)
    rcases h with h | h <;> exact abs_le.mpr ⟨by omega, by omega⟩
  by_cases h : S.Nonempty
  · obtain ⟨b, hb⟩ := h
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hb).2
    let f (b : Fin (K + 1)) := u - (b.val : ℤ)
    have hinj : Function.Injective f := by
      intro a b he
      apply Fin.ext
      dsimp [f] at he
      omega
    have hsub : S.image f ⊆ ({t i, t i + ε i} : Finset ℤ) := by
      intro x hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hc).2
      have e : i = j := by
        by_contra hne
        have hl := abs_sub_le (t i) u (t j)
        rw [abs_sub_comm (t i) u] at hl
        have h := hsep i j hne
        have ha := hbound b i hi
        have hb := hbound c j hj
        omega
      subst j
      simpa [f, Finset.mem_insert] using hj
    have hc : ({t i, t i + ε i} : Finset ℤ).card ≤ 2 := by
      exact Finset.card_insert_le _ _
    rw [← Finset.card_image_of_injective S hinj]
    exact (Finset.card_le_card hsub).trans hc
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    change S.card ≤ 2
    rw [h, Finset.card_empty]
    exact Nat.zero_le _

/-- For each disagreement length the translate bound costs at most
`(early.card + 2) * clockBudget` choices of the adjustment. -/
theorem exists_safe_adjustment {I V : Type*} [AddCommGroup V]
    (P Λ A : Finset ℤ) (clock : ℤ →+ V) (W : Set V) (t ε : I → ℤ)
    (K clockBudget : ℕ) (D : ℤ) (hD : 0 ≤ D)
    (hε : ∀ i, |ε i| ≤ D)
    (hsep : ∀ i j, i ≠ j → 2 * (D + K) < |t i - t j|)
    (hsmall : Λ.card * ((P.card + 2) * clockBudget) < K + 1)
    (hP : ∀ p ∈ P, ∀ b : Fin (K + 1), p + (b.val : ℤ) ∈ A)
    (ht : ∀ i, ∀ b : Fin (K + 1), t i + (b.val : ℤ) ∈ A ∧ t i + ε i + (b.val : ℤ) ∈ A)
    (hclock : ∀ lag ∈ Λ, (A.filter (fun u => clock (lag + u) ∈ W)).card ≤ clockBudget) :
    ∃ b : Fin (K + 1), ∀ lag ∈ Λ,
      (∀ p ∈ P, clock (lag + (p + (b.val : ℤ))) ∉ W) ∧
      ∀ i, clock (lag + (t i + (b.val : ℤ))) ∉ W ∧
        clock (lag + (t i + ε i + (b.val : ℤ))) ∉ W := by
  let bad (lag : ℤ) (b : Fin (K + 1)) :=
    (∃ p ∈ P, clock (lag + (p + (b.val : ℤ))) ∈ W) ∨
      ∃ i, clock (lag + (t i + (b.val : ℤ))) ∈ W ∨ clock (lag + (t i + ε i + (b.val : ℤ))) ∈ W
  have hbad (lag : ℤ) (hlag : lag ∈ Λ) :
      (@Finset.filter (Fin (K + 1)) (bad lag) (Classical.decPred (bad lag)) Finset.univ).card ≤
        (P.card + 2) * clockBudget := by
    let E (u : ℤ) := (Finset.univ : Finset (Fin (K + 1))).filter (fun b => u - b.val ∈ P)
    let J (u : ℤ) := (Finset.univ : Finset (Fin (K + 1))).filter
      (fun b => ∃ i, u - (b.val : ℤ) = t i ∨ u - (b.val : ℤ) = t i + ε i)
    let badInts := A.filter (fun u => clock (lag + u) ∈ W)
    let candidates := @Finset.filter (Fin (K + 1)) (bad lag) (Classical.decPred (bad lag)) Finset.univ
    have hsub : candidates ⊆ badInts.biUnion (fun u => E u ∪ J u) := by
      intro b hb
      have he := (@Finset.mem_filter _ (bad lag) (Classical.decPred (bad lag)) _ b).mp hb
      rcases he.2 with ⟨p, hp, he⟩ | ⟨i, he | he⟩
      · refine Finset.mem_biUnion.mpr ⟨p + b.val, Finset.mem_filter.mpr ⟨hP p hp b, he⟩, ?_⟩
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hp⟩)
      · refine Finset.mem_biUnion.mpr ⟨t i + b.val, Finset.mem_filter.mpr ⟨(ht i b).1, he⟩, ?_⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨i, Or.inl (add_sub_cancel_right _ _)⟩⟩)
      · refine Finset.mem_biUnion.mpr ⟨t i + ε i + b.val, Finset.mem_filter.mpr ⟨(ht i b).2, he⟩, ?_⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨i, Or.inr (add_sub_cancel_right _ _)⟩⟩)
    change candidates.card ≤ _
    calc
      _ ≤ (badInts.biUnion fun u => E u ∪ J u).card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ badInts, (E u ∪ J u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ badInts, (P.card + 2) := by
        apply Finset.sum_le_sum
        intro u _
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add
          (early_forbidden_count P K u) (deep_forbidden_count K t ε u D hD hε hsep))
      _ = badInts.card * (P.card + 2) := by simp
      _ ≤ clockBudget * (P.card + 2) :=
        Nat.mul_le_mul_right _ (hclock lag hlag)
      _ = (P.card + 2) * clockBudget := Nat.mul_comm _ _
  obtain ⟨b, hb⟩ := exists_avoiding_finset Λ bad ((P.card + 2) * clockBudget) hbad
    (by simpa only [Fintype.card_fin] using hsmall)
  refine ⟨b, fun lag hlag => ⟨fun x hx h => hb lag hlag (Or.inl ⟨x, hx, h⟩), ?_⟩⟩
  exact fun i => ⟨fun h => hb lag hlag (Or.inr ⟨i, Or.inl h⟩),
    fun h => hb lag hlag (Or.inr ⟨i, Or.inr h⟩)⟩

end StarHeight.Params
