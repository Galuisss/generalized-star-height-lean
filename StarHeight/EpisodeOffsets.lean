module

public import StarHeight.EpisodeCompetition

@[expose] public section

namespace StarHeight
namespace EpisodeCompetition

open Finset
open scoped Classical

private abbrev Enumeration (S : Finset ℤ) := Fin 5 × (Fin 4 → ↥S)

private def enumerationBag (S : Finset ℤ) (f : Fin 4 → ↥S) : Multiset ℤ :=
  List.ofFn fun i => (f i).1

private theorem enumerate_bag (S : Finset ℤ) (m : Multiset ℤ)
    (hm : m.card = 4) (hsub : ∀ a ∈ m, a ∈ S) :
    ∃ f : Fin 4 → ↥S, enumerationBag S f = m := by
  obtain ⟨l, rfl⟩ := Quotient.exists_rep m
  change l.length = 4 at hm
  let f (i : Fin 4) : ↥S := ⟨l.get (Fin.cast hm.symm i), hsub _ (List.get_mem _ _)⟩
  exact ⟨f, congrArg (fun l : List ℤ => (l : Multiset ℤ))
    ((List.ofFn_congr hm l.get).symm.trans (List.ofFn_get l))⟩

private noncomputable def excluded (S : Finset ℤ) : Finset ℤ :=
  (Finset.univ : Finset (Enumeration S × Enumeration S)).image fun p =>
    ((enumerationBag S p.2.2).sum - (enumerationBag S p.1.2).sum) / ((p.1.1.val : ℤ) - p.2.1.val)

private theorem card_excluded (S : Finset ℤ) : (excluded S).card ≤ 25 * S.card ^ 8 := by
  unfold excluded
  refine Finset.card_image_le.trans_eq ?_
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_coe]
  ring

private noncomputable def zeroed (x : ℤ) (m : Multiset ℤ) : Multiset ℤ :=
  m.filter (· ≠ x) + Multiset.replicate (m.count x) 0

private theorem with_copies (x : ℤ) (m : Multiset ℤ) :
    m.filter (· ≠ x) + Multiset.replicate (m.count x) x = m := by
  rw [← Multiset.filter_eq', add_comm]
  exact Multiset.filter_add_not _ _

private theorem zeroed_card (x : ℤ) (m : Multiset ℤ) : (zeroed x m).card = m.card := by
  simpa [zeroed] using congrArg Multiset.card (with_copies x m)

private theorem zeroed_sum (x : ℤ) (m : Multiset ℤ) : m.sum = (zeroed x m).sum + m.count x * x := by
  simpa [zeroed, Multiset.sum_replicate, nsmul_eq_mul] using
    (congrArg Multiset.sum (with_copies x m)).symm

private theorem zeroed_support {x : ℤ} {S : Finset ℤ} (h0 : 0 ∈ S) {m : Multiset ℤ}
    (hm : ∀ a ∈ m, a ∈ insert x S) : ∀ a ∈ zeroed x m, a ∈ S := by
  intro a ha
  rcases Multiset.mem_add.mp ha with ha | ha
  · have h := Multiset.mem_filter.mp ha
    exact (Finset.mem_insert.mp (hm a h.1)).resolve_left h.2
  · obtain rfl := (Multiset.mem_replicate.mp ha).2
    exact h0

private theorem four_sum_insert {S : Finset ℤ} (hS : FourSumUnique S)
    (h0 : 0 ∈ S) {x : ℤ} (hx : x ∉ excluded S) :
    FourSumUnique (insert x S) := by
  intro m n hm hn hmS hnS hsum
  have he₁ := zeroed_sum x m
  have he₂ := zeroed_sum x n
  have hcount : m.count x = n.count x := by
    by_contra hne
    obtain ⟨u, hu⟩ := enumerate_bag S (zeroed x m) ((zeroed_card x m).trans hm)
      (zeroed_support h0 hmS)
    obtain ⟨v, hv⟩ := enumerate_bag S (zeroed x n) ((zeroed_card x n).trans hn)
      (zeroed_support h0 hnS)
    have hm' : m.count x < 5 := (Multiset.count_le_card x m).trans_lt (by omega)
    have hn' : n.count x < 5 := (Multiset.count_le_card x n).trans_lt (by omega)
    let k : Fin 5 := ⟨m.count x, hm'⟩
    let l : Fin 5 := ⟨n.count x, hn'⟩
    apply hx
    refine Finset.mem_image.mpr ⟨((k, u), (l, v)), Finset.mem_univ _, ?_⟩
    dsimp only
    rw [hu, hv]
    change ((zeroed x n).sum - (zeroed x m).sum) / ((m.count x : ℤ) - n.count x) = x
    have hcalc : (zeroed x n).sum - (zeroed x m).sum = ((m.count x : ℤ) - n.count x) * x := by
      linarith [he₁, he₂, hsum]
    rw [hcalc, Int.mul_ediv_cancel_left]
    exact sub_ne_zero.mpr (by exact_mod_cast hne)
  have hsum' : (zeroed x m).sum = (zeroed x n).sum := by
    rw [hcount] at he₁
    linarith [he₁, he₂, hsum]
  have hzero := hS _ _ ((zeroed_card x m).trans hm) ((zeroed_card x n).trans hn)
    (zeroed_support h0 hmS) (zeroed_support h0 hnS) hsum'
  unfold zeroed at hzero
  rw [hcount] at hzero
  have hfilter := add_right_cancel hzero
  rw [← with_copies x m, ← with_copies x n, hcount, hfilter]

/-- The four-sum positions can be chosen in an interval of polynomial length. -/
theorem exists_four_sum_offsets (n : ℕ) :
    ∃ P : Finset ℤ, P.card = n ∧ FourSumUnique P ∧ ∀ p ∈ P,
      0 < p ∧ p ≤ (n : ℤ) * (25 * ((n : ℤ) + 1) ^ 8 + 1) := by
  classical
  let W : ℕ := 25 * (n + 1) ^ 8 + 1
  have hW : 0 < W := by dsimp [W]; omega
  have hg (k : ℕ) (hk : k ≤ n) :
      ∃ S : Finset ℤ, S.card = k + 1 ∧ FourSumUnique S ∧ 0 ∈ S ∧
        ∀ x ∈ S, 0 ≤ x ∧ x ≤ (k : ℤ) * W := by
    induction k with
    | zero =>
      refine ⟨{0}, rfl, ?_, by simp, by simp⟩
      intro m b hm hb hmS hbS _
      have hm₀ : m = Multiset.replicate 4 0 := by
        apply Multiset.eq_replicate.mpr
        exact ⟨hm, fun a ha => by simpa using hmS a ha⟩
      have hb₀ : b = Multiset.replicate 4 0 := by
        apply Multiset.eq_replicate.mpr
        exact ⟨hb, fun a ha => by simpa using hbS a ha⟩
      exact hm₀.trans hb₀.symm
    | succ k ih =>
      obtain ⟨S, hS, huniq, h0, hs⟩ := ih (by omega)
      let above := Finset.Icc ((k : ℤ) * W + 1) (((k + 1 : ℕ) : ℤ) * W)
      have hcard : above.card = W := by
        rw [show above.card = ((((k + 1 : ℕ) : ℤ) * W + 1 - ((k : ℤ) * W + 1))).toNat from
          Int.card_Icc _ _]
        have he : (((k + 1 : ℕ) : ℤ) * W + 1 - ((k : ℤ) * W + 1)) = (W : ℤ) := by
          push_cast
          ring
        rw [he, Int.toNat_natCast]
      have hmore : (excluded S).card < above.card := by
        rw [hcard]
        apply (card_excluded S).trans_lt
        have he : S.card ^ 8 ≤ (n + 1) ^ 8 := pow_le_pow_left' (by omega) _
        dsimp [W]
        omega
      obtain ⟨x, hxA, hxE⟩ := Finset.exists_mem_notMem_of_card_lt_card hmore
      obtain ⟨hx₀, hx₁⟩ := Finset.mem_Icc.mp hxA
      have hxS : x ∉ S := fun h => by have hh := (hs x h).2; omega
      refine ⟨insert x S, by rw [Finset.card_insert_of_notMem hxS, hS],
        four_sum_insert huniq h0 hxE, Finset.mem_insert_of_mem h0, ?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨by
          have hprod : (0 : ℤ) ≤ (k : ℤ) * W := by positivity
          omega, hx₁⟩
      · exact ⟨(hs a ha).1, (hs a ha).2.trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity))⟩
  obtain ⟨S, hS, huniq, h0, hspan⟩ := hg n le_rfl
  refine ⟨S.erase 0, by rw [Finset.card_erase_of_mem h0, hS]; omega, ?_, ?_⟩
  · intro m b hm hb hmP hbP he
    exact huniq m b hm hb (fun a ha => (Finset.mem_erase.mp (hmP a ha)).2)
      (fun a ha => (Finset.mem_erase.mp (hbP a ha)).2) he
  · intro p hp
    obtain ⟨hn, hpS⟩ := Finset.mem_erase.mp hp
    exact ⟨lt_of_le_of_ne (hspan p hpS).1 (Ne.symm hn), by exact_mod_cast (hspan p hpS).2⟩

end EpisodeCompetition
end StarHeight
