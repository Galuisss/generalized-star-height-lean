module

public import StarHeight.EpisodeClockNet

@[expose] public section

namespace StarHeight
namespace EpisodeClock

open OAI.GeneralizedStarHeight
open Finset RobustClock

abbrev Partition (T : Type*) := (Fin 1 × T) → Bool

abbrev Vector (T C : Type*) := (Partition T ⊕ (Partition T × C)) → UnitAddCircle

def side {T : Type*} (p : Partition T) (a : T) : Bool := p (0, a)

variable {T C : Type*} [Fintype T] [DecidableEq T] [Fintype C]

noncomputable def failures {Q : Type*} [Fintype Q] (test : Q → Prop) : Finset Q := by
  classical
  exact univ.filter fun i => ¬ test i

@[simp] theorem mem_failures {Q : Type*} [Fintype Q] {test : Q → Prop} {i : Q} :
    i ∈ failures test ↔ ¬ test i := by
  classical
  simp [failures]

/-- Each sending and receiving test can discard a fixed small fraction of the partitions. -/
def WithinBudget {Q : Type*} [Fintype Q] (s : Finset Q) : Prop :=
  128 * s.card ≤ Fintype.card Q

noncomputable def allowedI (ε : ℝ) (s : ℕ) (a : T) : Set (Vector T C) :=
  {x | WithinBudget (failures fun p => x (Sum.inl p) ∈ FirstI ε (side p a)) ∧
    WithinBudget (failures fun p => BlockI s (side p a) (fun c => x (Sum.inr (p, c))))}

noncomputable def allowedJ (ε : ℝ) (s : ℕ) (a : T) : Set (Vector T C) :=
  {x | WithinBudget (failures fun p => x (Sum.inl p) ∈ FirstJ ε (side p a)) ∧
    WithinBudget (failures fun p => BlockJ s (side p a) (fun c => x (Sum.inr (p, c))))}

noncomputable def badFirst (ε : ℝ) (z : Vector T C) : Finset (Partition T) :=
  failures fun p => 6 * ε < ‖z (Sum.inl p)‖

noncomputable def badBatch (z : Vector T C) : Finset (Partition T) :=
  failures fun p => ∃ c, ‖z (Sum.inr (p, c))‖ ≤ 1 / 200

noncomputable def badTotals (ε : ℝ) : Set (Vector T C) :=
  {z | ¬ WithinBudget (badFirst ε z) ∨ ¬ WithinBudget (badBatch z)}

def edge (ε : ℝ) (s : ℕ) (z : Vector T C) (a b : T) : Prop :=
  ∃ i ∈ allowedI ε s a, ∃ j ∈ allowedJ ε s b, i + j = z

private theorem exists_good_partition {Q : Type*} [Fintype Q] [Nonempty Q]
    (good : Q → Prop) (hgood : 1 / 16 ≤ FiniteAvoidance.probability {p | good p})
    (t₁ t₂ t₃ t₄ : Q → Prop)
    (h₁ : WithinBudget (failures t₁)) (h₂ : WithinBudget (failures t₂))
    (h₃ : WithinBudget (failures t₃)) (h₄ : WithinBudget (failures t₄)) :
    ∃ p, good p ∧ t₁ p ∧ t₂ p ∧ t₃ p ∧ t₄ p := by
  classical
  let G := univ.filter good
  let D := failures t₁ ∪ failures t₂ ∪ failures t₃ ∪ failures t₄
  have hG : Fintype.card Q ≤ 16 * G.card := by
    have heq : {p | good p} = (G : Set Q) := by ext; simp [G]
    rw [heq, FiniteAvoidance.probability, FiniteAvoidance.mass_one_eq_card, Nat.card_coe_set_eq,
      Set.ncard_coe_finset, le_div_iff₀ (by positivity : (0 : ℝ) < Fintype.card Q)] at hgood
    exact_mod_cast (show (Fintype.card Q : ℝ) ≤ 16 * G.card by linarith)
  have hD : D.card ≤ (failures t₁).card + (failures t₂).card + (failures t₃).card + (failures t₄).card := by
    unfold D
    have hb₁ := Finset.card_union_le (failures t₁) (failures t₂)
    have hb₂ := Finset.card_union_le (failures t₁ ∪ failures t₂) (failures t₃)
    have hb₃ := Finset.card_union_le (failures t₁ ∪ failures t₂ ∪ failures t₃) (failures t₄)
    omega
  by_contra! hn
  have hsub : G ⊆ D := by
    intro p hp
    have h := hn p ((Finset.mem_filter.mp hp).2)
    simp only [D, Finset.mem_union, mem_failures]
    tauto
  have hnq : 0 < Fintype.card Q := Fintype.card_pos
  have hGD := Finset.card_le_card hsub
  unfold WithinBudget at h₁ h₂ h₃ h₄
  omega

private theorem probability_separated {a b : T} (hab : a ≠ b) :
    (1 / 16 : ℝ) ≤ FiniteAvoidance.probability {p : Partition T | side p a ≠ side p b} := by
  have hf : TagPartitions.Feasible a b a a := by
    refine ⟨hab, ?_⟩
    intro h
    have hb : b ∈ ({a, a} : Finset T) := h ▸ (by simp)
    exact hab (by simpa [eq_comm] using hb)
  refine (TagPartitions.probability_satisfies 1 (0 : Fin 1) hf).trans ?_
  apply FiniteAvoidance.probability_mono
  intro p hp
  exact fun he => by simp [side, hp.1, hp.2.1] at he

private theorem unique_edge {ε : ℝ} (hε : 0 < ε) (s : ℕ)
    (hC : Fintype.card C = 2 * s + 1) {z : Vector T C} {a b c d : T}
    (hab : a ≠ b) (h₁ : edge ε s z a b) (h₂ : edge ε s z c d) : c = a ∧ d = b := by
  classical
  obtain ⟨i, hi, j, hj, hij⟩ := h₁
  obtain ⟨i', hi', j', hj', hij'⟩ := h₂
  have hpair : ({a, b} : Finset T) = {c, d} := by
    by_contra hne
    have hgood := TagPartitions.probability_satisfies 1 (0 : Fin 1) (show
      TagPartitions.Feasible a b c d from ⟨hab, hne⟩)
    obtain ⟨p, ⟨ha, hb, hcd⟩, hia, hjb, hic, hjd⟩ :=
      exists_good_partition _ hgood _ _ _ _ hi.1 hj.1 hi'.1 hj'.1
    change side p a = false at ha
    change side p b = true at hb
    change side p c = side p d at hcd
    rw [ha] at hia
    rw [hb] at hjb
    have hlo := first_left_right hia hjb
    rw [← hcd] at hjd
    have hhi := first_same_side (side p c) hic hjd
    have he := congrFun (hij.trans hij'.symm) (Sum.inl p)
    change i (Sum.inl p) + j (Sum.inl p) = i' (Sum.inl p) + j' (Sum.inl p) at he
    rw [he] at hlo
    linarith
  have ha : a = c ∨ a = d := by
    have hm : a ∈ ({c, d} : Finset T) := hpair ▸ (by simp)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hb : b = c ∨ b = d := by
    have hm : b ∈ ({c, d} : Finset T) := hpair ▸ (by simp)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hor : (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by aesop
  rcases hor with h | ⟨rfl, rfl⟩
  · exact h
  · obtain ⟨p, hp, hia, hj'a, hi'b, hjb⟩ :=
      exists_good_partition _ (probability_separated hab) _ _ _ _ hi.2 hj'.2 hi'.2 hj.2
    exfalso
    apply block_reversal_false s hC hp hia hj'a hi'b hjb
    funext k
    exact congrFun (hij.trans hij'.symm) (Sum.inr (p, k))

theorem graph_alternative {ε : ℝ} (hε : 0 < ε) (s : ℕ)
    (hC : Fintype.card C = 2 * s + 1) (z : Vector T C) :
    (∀ a b, edge ε s z a b → a = b) ∨
      ∃ a b, a ≠ b ∧ edge ε s z a b ∧ ∀ c d, edge ε s z c d → c = a ∧ d = b := by
  classical
  by_cases h : ∃ a b, a ≠ b ∧ edge ε s z a b
  · obtain ⟨a, b, hab, he⟩ := h
    exact Or.inr ⟨a, b, hab, he, fun c d he' => unique_edge hε s hC hab he he'⟩
  · exact Or.inl (fun a b he => by by_contra hab; exact h ⟨a, b, hab, he⟩)

private theorem budget_of_subset {Q : Type*} [Fintype Q] {s t : Finset Q} (h : s ⊆ t)
    (ht : WithinBudget t) : WithinBudget s :=
  (Nat.mul_le_mul_left _ (Finset.card_le_card h)).trans ht

/-- Outside the bad set each diagonal has a split with uniform positive clearance. -/
theorem clock_ball {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    (hρ₀ : ρ ≤ ε / 2) (hρ₁ : ρ ≤ 1 / 96) (hρ₂ : ρ ≤ 1 / 400)
    (s : ℕ) (hC : Fintype.card C = 2 * s + 1)
    (z : Vector T C) (a : T) (hz : z ∉ badTotals ε) :
    ∃ i : Vector T C, ∀ x, dist x i < ρ → x ∈ allowedI ε s a ∧ z - x ∈ allowedJ ε s a := by
  classical
  have hz₁ : WithinBudget (badFirst ε z) := by by_contra h; exact hz (Or.inl h)
  have hz₂ : WithinBudget (badBatch z) := by by_contra h; exact hz (Or.inr h)
  have hA (p : Partition T) : ∃ i j : UnitAddCircle, i + j = z (Sum.inl p) ∧
      (6 * ε < ‖z (Sum.inl p)‖ → ∀ h, ‖h‖ ≤ ρ →
        i + h ∈ FirstI ε (side p a) ∧ j - h ∈ FirstJ ε (side p a)) := by
    by_cases hp : 6 * ε < ‖z (Sum.inl p)‖
    · obtain ⟨i, j, hij, hd⟩ := first_interior hε (side p a) _ hp
      exact ⟨i, j, hij, fun _ h hh => hd h (hh.trans hρ₀)⟩
    · exact ⟨0, z (Sum.inl p), zero_add _, fun h => (hp h).elim⟩
  have hB (p : Partition T) : ∃ i j : C → UnitAddCircle,
      i + j = (fun c => z (Sum.inr (p, c))) ∧
      ((∃ c, ‖z (Sum.inr (p, c))‖ ≤ 1 / 200) →
        ∀ h : C → UnitAddCircle, (∀ c, ‖h c‖ ≤ ρ) →
          BlockI s (side p a) (i + h) ∧ BlockJ s (side p a) (j - h)) := by
    by_cases hp : ∃ c, ‖z (Sum.inr (p, c))‖ ≤ 1 / 200
    · obtain ⟨i, j, hij, hd⟩ := block_interior s hC (side p a) _ hp hρ₁ hρ₂
      exact ⟨i, j, hij, fun _ h hh => hd h hh⟩
    · exact ⟨0, (fun c => z (Sum.inr (p, c))), zero_add _, fun h => (hp h).elim⟩
  choose iA jA hsA hpA using hA
  choose iB jB hsB hpB using hB
  let i : Vector T C := Sum.elim iA (fun pc => iB pc.1 pc.2)
  let j : Vector T C := Sum.elim jA (fun pc => jB pc.1 pc.2)
  have hij : i + j = z := by
    funext c
    rcases c with p | pc
    · exact hsA p
    · exact congrFun (hsB pc.1) pc.2
  refine ⟨i, fun x hx => ?_⟩
  let h := x - i
  have hh (c) : ‖h c‖ ≤ ρ :=
    le_of_lt (by simpa only [h, Pi.sub_apply, dist_eq_norm] using (dist_pi_lt_iff hρ).mp hx c)
  have hi : i + h = x := by dsimp [h]; abel
  have hj : j - h = z - x := by rw [← hij]; dsimp [h]; abel
  rw [← hj, ← hi]
  refine ⟨⟨budget_of_subset ?_ hz₁, budget_of_subset ?_ hz₂⟩,
    ⟨budget_of_subset ?_ hz₁, budget_of_subset ?_ hz₂⟩⟩
  · intro p hp
    simp only [badFirst, mem_failures] at hp ⊢
    exact fun hgood => hp ((hpA p hgood (h (Sum.inl p)) (hh _)).1)
  · intro p hp
    simp only [badBatch, mem_failures] at hp ⊢
    exact fun hgood => hp ((hpB p hgood (fun c => h (Sum.inr (p, c))) (fun c => hh _)).1)
  · intro p hp
    simp only [badFirst, mem_failures] at hp ⊢
    exact fun hgood => hp ((hpA p hgood (h (Sum.inl p)) (hh _)).2)
  · intro p hp
    simp only [badBatch, mem_failures] at hp ⊢
    exact fun hgood => hp ((hpB p hgood (fun c => h (Sum.inr (p, c))) (fun c => hh _)).2)

end EpisodeClock
end StarHeight
