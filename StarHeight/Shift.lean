module

public import OAI.Computability.StarHeight.ShiftTable
public import Mathlib.InformationTheory.Hamming

@[expose] public section

namespace StarHeight

open OAI.GeneralizedStarHeight
open ShiftCombinatorics

variable {A I S : Type*} [DecidableEq I]

private noncomputable def completeShift [AddCommGroup S] (P : Set (I → A))
    (prescribed raw : (I → A) → S) : (I → A) → S := by
  classical
  exact fun c => if c ∈ P then prescribed c else raw c

private noncomputable def goodLines [Fintype I] (a : I → A) (P : Set (I → A)) :
    Finset I := by
  classical
  exact Finset.univ.filter fun i => Disjoint (offLine a i) P

private theorem mem_goodLines [Fintype I] {a : I → A} {P : Set (I → A)} {i : I} :
    i ∈ goodLines a P ↔ Disjoint (offLine a i) P := by
  classical
  simp [goodLines]

private theorem offLine_subset_support (a : I → A) (i : I) :
    offLine a i ⊆ starSupport a := by
  rintro c ⟨b, rfl⟩
  exact Or.inr ⟨i, b, rfl⟩

private theorem hammingDist_le_one_of_mem_support [Fintype I] [DecidableEq A]
    {a b : I → A} (hb : b ∈ starSupport a) : hammingDist a b ≤ 1 := by
  rcases hb with (rfl | ⟨j, m, rfl⟩)
  · simp
  · have hs : (Finset.univ.filter fun i => a i ≠ Function.update a j m i) ⊆ {j} := by
      intro i hi
      have hne := (Finset.mem_filter.mp hi).2
      exact Finset.mem_singleton.mpr (by contrapose! hne; simp [Function.update_of_ne hne])
    simpa [hammingDist] using Finset.card_le_card hs

private theorem card_goodLines_ge [Fintype I] [DecidableEq A]
    (a : I → A) (P : Set (I → A)) (hP : P.Pairwise fun b c => 3 ≤ hammingDist b c) :
    Fintype.card I - 1 ≤ (goodLines a P).card := by
  classical
  have h₀ : ((Finset.univ : Finset I) \ goodLines a P).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hij
    have not_free (k : I) (hk : k ∈ (Finset.univ : Finset I) \ goodLines a P) :
        ∃ b ∈ offLine a k, b ∈ P := by
      have h := (Finset.mem_sdiff.mp hk).2
      rw [mem_goodLines, Set.not_disjoint_iff] at h
      exact h
    obtain ⟨b, hbi, hb⟩ := not_free i hi
    obtain ⟨c, hcj, hc⟩ := not_free j hj
    have hn : b ≠ c := by
      rintro rfl
      exact Set.disjoint_left.mp (offLine_pairwise a hij) hbi hcj
    have hba := hammingDist_le_one_of_mem_support (offLine_subset_support a i hbi)
    have hca := hammingDist_le_one_of_mem_support (offLine_subset_support a j hcj)
    have ht := hammingDist_triangle b a c
    rw [hammingDist_comm b a] at ht
    have hl := hP hb hc hn
    omega
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at h₀
  omega

variable [AddCommGroup S]

private def prescribedBad (a : I → A) (f : (I → A) → S) (P : Set (I → A))
    (prescribed : (I → A) → S) : Set ((I → A) → S) :=
  {raw | completeShift P prescribed raw ∈ badEvent f a}

private theorem prescribedBad_dependsOn (a : I → A) (f : (I → A) → S) (P : Set (I → A))
    (prescribed : (I → A) → S) :
    FiniteProduct.DependsOn (prescribedBad a f P prescribed) (starSupport a) := by
  classical
  intro β γ he
  apply badEvent_dependsOn
  intro c hc
  simp [completeShift, he hc]

omit [AddCommGroup S] in
private theorem equal_line_iff_eqOn (a : I → A) (i : I) (q : (I → A) → S) :
    (∀ b : A, q (Function.update a i b) = q a) ↔ Set.EqOn q (fun _ => q a) (offLine a i) := by
  constructor
  · intro h c hc
    obtain ⟨b, rfl⟩ := hc
    exact h b
  · intro h b
    by_cases hb : b = a i
    · simp [hb]
    · exact h ⟨⟨b, hb⟩, rfl⟩

private noncomputable def recenter (a : I → A) (f : (I → A) → S) (P : Set (I → A))
    (prescribed : (I → A) → S) : ((I → A) → S) ≃ ((I → A) → S) := by
  classical
  exact if a ∈ P then FiniteProduct.translationEquiv (fun c => f c - (f a + prescribed a))
    else (FiniteProduct.translationEquiv f).trans (FiniteProduct.centeredEquiv a)

private theorem recenter_eqOn_iff (a : I → A) (f : (I → A) → S) (P : Set (I → A))
    (prescribed raw : (I → A) → S) (i : I) (hi : Disjoint (offLine a i) P) :
    Set.EqOn (recenter a f P prescribed raw) (fun _ => 0) (offLine a i) ↔
      ∀ b : A, f (Function.update a i b) + completeShift P prescribed raw (Function.update a i b) =
        f a + completeShift P prescribed raw a := by
  classical
  rw [equal_line_iff_eqOn a i (fun c => f c + completeShift P prescribed raw c)]
  change (∀ c ∈ offLine a i, recenter a f P prescribed raw c = 0) ↔
    (∀ c ∈ offLine a i, f c + completeShift P prescribed raw c =
      f a + completeShift P prescribed raw a)
  apply forall_congr'
  intro c
  apply imp_congr_right
  rintro ⟨b, rfl⟩
  have hb := update_ne_center a i b.2
  have hc : Function.update a i b.1 ∉ P := fun h => Set.disjoint_left.mp hi ⟨b, rfl⟩ h
  by_cases ha : a ∈ P
  · simp [recenter, completeShift, ha, hc, FiniteProduct.translationEquiv, sub_add_eq_add_sub, sub_eq_zero]
  · simp [recenter, completeShift, ha, hc, FiniteProduct.translationEquiv,
      FiniteProduct.centeredEquiv, hb, sub_eq_zero]

private theorem probability_prescribedBad_le [Fintype I] [Fintype A] [DecidableEq A] [Fintype S]
    (a : I → A) (f : (I → A) → S) (P : Set (I → A))
    (hP : P.Pairwise fun b c => 3 ≤ hammingDist b c) (prescribed : (I → A) → S) :
    FiniteAvoidance.probability (prescribedBad a f P prescribed) ≤
      (1 - ((Fintype.card S : ℝ) ^ (Fintype.card A - 1))⁻¹) ^ (Fintype.card I - 1) := by
  classical
  let E (i : I) : Set ((I → A) → S) := {γ | Set.EqOn γ (fun _ => 0) (offLine a i)}ᶜ
  let J := goodLines a P
  let e := recenter a f P prescribed
  let T := FiniteProduct.allEvents E J
  have hsub : prescribedBad a f P prescribed ⊆ e ⁻¹' T := by
    intro raw hraw i hi hatt
    exact hraw ⟨i, (recenter_eqOn_iff a f P prescribed raw i (mem_goodLines.mp hi)).mp hatt⟩
  have hprob : FiniteAvoidance.probability (e ⁻¹' T) =
      (1 - ((Fintype.card S : ℝ) ^ (Fintype.card A - 1))⁻¹) ^ J.card := by
    rw [FiniteAvoidance.probability_eq_of_equiv (e ⁻¹' T) T (e.subtypeEquiv (fun _ => Iff.rfl))]
    rw [FiniteProduct.probability_allEvents E (offLine a)
      (fun i => (FiniteProduct.agreement_dependsOn _ _).compl) (offLine_pairwise a)]
    have hE (i : I) : FiniteAvoidance.probability (E i) =
        1 - ((Fintype.card S : ℝ) ^ (Fintype.card A - 1))⁻¹ := by
      rw [FiniteAvoidance.probability_compl, FiniteProduct.probability_agreement, card_offLine]
    simp only [hE, Finset.prod_const]
  have hm : FiniteAvoidance.probability (prescribedBad a f P prescribed) ≤
      FiniteAvoidance.probability (e ⁻¹' T) :=
    div_le_div_of_nonneg_right (FiniteAvoidance.mass_mono (fun _ => zero_le_one) hsub) (by positivity)
  rw [hprob] at hm
  refine hm.trans (pow_le_pow_of_le_one ?_ ?_ (card_goodLines_ge a P hP))
  · exact sub_nonneg.mpr (inv_le_one_of_one_le₀
      (one_le_pow₀ (by exact_mod_cast Fintype.card_pos)))
  · exact sub_le_self _ (by positivity)

private theorem eventually_shift_bound (a q r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ g₀ : ℕ, 3 ≤ g₀ ∧ ∀ g ≥ g₀,
      4 * (q * (1 + g * a + (g : ℝ) ^ 2 * a ^ 2) + 1) * r ^ (g - 1) ≤ 1 := by
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hr hr'
  have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 hr hr'
  have h2 := tendsto_pow_const_mul_const_pow_of_lt_one 2 hr hr'
  have ht : Filter.Tendsto
      (fun n : ℕ => 4 * (q * (1 + (n + 1) * a + (n + 1 : ℝ) ^ 2 * a ^ 2) + 1) * r ^ n)
      Filter.atTop (nhds 0) := by
    have ht' := ((h0.const_mul (4 * (q * (1 + a + a ^ 2) + 1))).add
      (h1.const_mul (4 * q * (a + 2 * a ^ 2)))).add (h2.const_mul (4 * q * a ^ 2))
    convert ht' using 1
    · ext n
      simp only [pow_one]
      ring
    · simp only [mul_zero, add_zero]
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max 3 (n₀ + 1), le_max_left _ _, ?_⟩
  intro g hg
  have hn : n₀ ≤ g - 1 := by omega
  have h := (hn₀ (g - 1) hn).le
  have hg₁ : 1 ≤ g := by omega
  have h' : ((g - 1 : ℕ) : ℝ) + 1 = g := by exact_mod_cast Nat.sub_add_cancel hg₁
  simpa only [h'] using h

/-- For sufficiently many coordinates, a shift table makes some coordinate line constant
for each cell and each input. The shift may be prescribed on any set of cells
at pairwise Hamming distance at least three. -/
theorem exists_shiftTable (A X S : Type*) [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype X] [Fintype S] [AddCommGroup S] :
    ∃ g₀ : ℕ, 3 ≤ g₀ ∧ ∀ g ≥ g₀, ∀ (f : (Fin g → A) → X → S)
      (P : Set (Fin g → A)) (prescribed : (Fin g → A) → S),
      (P.Pairwise fun a b => 3 ≤ hammingDist a b) →
      ∃ β : (Fin g → A) → S, Set.EqOn β prescribed P ∧
        ∀ (a : Fin g → A) (x : X), ∃ j : Fin g, ∀ m : A,
          f (Function.update a j m) x + β (Function.update a j m) = f a x + β a := by
  classical
  let r : ℝ := 1 - ((Fintype.card S : ℝ) ^ (Fintype.card A - 1))⁻¹
  have hq : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hpow := one_le_pow₀ (n := Fintype.card A - 1) hq
  have hr₀ : 0 ≤ r := sub_nonneg.mpr (inv_le_one_of_one_le₀ hpow)
  have hr₁ : r < 1 := sub_lt_self _ (by positivity)
  obtain ⟨g₀, hg₀, hbound⟩ := eventually_shift_bound (Fintype.card A) (Fintype.card X) r hr₀ hr₁
  refine ⟨g₀, hg₀, ?_⟩
  intro g hg f P prescribed hP
  let C := Fin g → A
  let Ω := C → S
  let B (j : X × C) : Set Ω := prescribedBad j.2 (fun c => f c j.1) P prescribed
  let N (j : X × C) : Finset (X × C) :=
    Finset.univ ×ˢ nearCenters j.2
  let D := Fintype.card X * (1 + g * Fintype.card A + g ^ 2 * Fintype.card A ^ 2)
  let p : ℝ := r ^ (g - 1)
  have hp : 4 * ((D : ℝ) + 1) * p ≤ 1 := by
    simpa only [D, p, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow] using hbound g hg
  obtain ⟨s, hs₀, hs₁, hps⟩ := FiniteAvoidance.local_parameter D p hp
  have htotal : 0 < FiniteAvoidance.mass (fun _ : Ω => (1 : ℝ)) Set.univ := by
    rw [FiniteAvoidance.mass_one_univ]
    exact_mod_cast Fintype.card_pos
  have hdegree (j : X × C) : (N j).card ≤ D := by
    rw [Finset.card_product, Finset.card_univ]
    exact Nat.mul_le_mul_left _ (by simpa only [Fintype.card_fin] using card_nearCenters j.2)
  have hbad (j : X × C) : FiniteAvoidance.mass (fun _ : Ω => (1 : ℝ)) (B j) ≤
      s * (1 - s) ^ D * FiniteAvoidance.mass (fun _ : Ω => (1 : ℝ)) Set.univ := by
    have hb : FiniteAvoidance.probability (B j) ≤ p := by
      simpa only [Fintype.card_fin] using
        probability_prescribedBad_le j.2 (fun c => f c j.1) P hP prescribed
    have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    rw [FiniteAvoidance.mass_one_univ]
    exact ((div_le_iff₀ hc).mp hb).trans (mul_le_mul_of_nonneg_right hps hc.le)
  have hind (j : X × C) (J : Finset (X × C)) (_hj : j ∉ J) (hJ : Disjoint J (N j)) :
      FiniteAvoidance.mass (fun _ : Ω => (1 : ℝ)) (B j ∩ FiniteAvoidance.avoids B J) *
          FiniteAvoidance.mass (fun _ : Ω => (1 : ℝ)) Set.univ =
        FiniteAvoidance.mass (fun _ : Ω => (1 : ℝ)) (B j) *
          FiniteAvoidance.mass (fun _ : Ω => (1 : ℝ)) (FiniteAvoidance.avoids B J) := by
    apply FiniteProduct.independent_of_disjoint_support _ _
      (starSupport j.2) (FiniteProduct.supportUnion (fun k : X × C => starSupport k.2) J)
    · exact prescribedBad_dependsOn _ _ _ _
    · exact FiniteProduct.allEvents_dependsOn (fun k => (B k)ᶜ) _
        (fun k => (prescribedBad_dependsOn _ _ _ _).compl) J
    · apply Set.disjoint_left.mpr
      rintro c hc ⟨k, hk, hck⟩
      apply Finset.disjoint_left.mp hJ hk
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, mem_nearCenters_of_shared hc hck⟩
  have hav := FiniteAvoidance.local_lemma (fun _ : Ω => (1 : ℝ))
    (fun _ => zero_le_one) htotal B N D s hs₀ hs₁ hdegree hbad hind Finset.univ
  obtain ⟨raw, hraw⟩ := FiniteAvoidance.nonempty_of_mass_pos hav
  refine ⟨completeShift P prescribed raw, ?_, ?_⟩
  · intro a ha
    simp [completeShift, ha]
  · intro a x
    exact not_not.mp (hraw (x, a) (Finset.mem_univ _))

section Predicted

variable {M : Type*} {g : ℕ} [NeZero g]

/-- A cell records the actual entries and three successive predicted entries. -/
def predictedCell (d predicted : Fin g → M) : Fin g → M × M × M × M :=
  fun i => (d i, predicted i, predicted (i + 1), predicted (i + 2))

/-- A change to a predicted value changes three distinct coordinates of the encoded cell. -/
theorem predictedCell_hammingDist [DecidableEq M] (hg : 3 ≤ g)
    {d e d' e' : Fin g → M} (hne : e ≠ e') :
    3 ≤ hammingDist (predictedCell d e) (predictedCell d' e') := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have h1 : (1 : Fin g) ≠ 0 := by
    intro h
    have h' := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 1 < g by omega)] at h'
  have h2 : (2 : Fin g) ≠ 0 := by
    intro h
    have h' := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 2 < g by omega)] at h'
  have h12 : (1 : Fin g) ≠ 2 := by
    intro h
    have h' := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 1 < g by omega),
      Nat.mod_eq_of_lt (show 2 < g by omega)] at h'
  have hi1 : i ≠ i - 1 := by
    intro h
    exact h1 (sub_eq_self.mp h.symm)
  have hi2 : i ≠ i - 2 := by
    intro h
    exact h2 (sub_eq_self.mp h.symm)
  have hi12 : i - 1 ≠ i - 2 := fun h => h12 (sub_right_injective h)
  have h₀ : predictedCell d e i ≠ predictedCell d' e' i :=
    fun h => hi (congrArg (fun x => x.2.1) h)
  have h₁ : predictedCell d e (i - 1) ≠ predictedCell d' e' (i - 1) := by
    intro h
    exact hi (by simpa [predictedCell] using congrArg (fun x => x.2.2.1) h)
  have h₂ : predictedCell d e (i - 2) ≠ predictedCell d' e' (i - 2) := by
    intro h
    exact hi (by simpa [predictedCell] using congrArg (fun x => x.2.2.2) h)
  let t : Finset (Fin g) := {i, i - 1, i - 2}
  have ht : t.card = 3 := by simp [t, hi1, hi2, hi12]
  rw [← ht]
  apply Finset.card_le_card
  intro j hj
  simp only [t, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with (rfl | rfl | rfl)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂⟩

theorem predicted_cells_pairwise [DecidableEq M] (hg : 3 ≤ g) :
    (Set.range (fun d : Fin g → M => predictedCell d d)).Pairwise
      fun a b => 3 ≤ hammingDist a b := by
  rintro a ⟨d, rfl⟩ b ⟨d', rfl⟩ hne
  exact predictedCell_hammingDist hg (fun h => hne (by rw [h]))

end Predicted

end StarHeight
