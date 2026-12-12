module

public import StarHeight.EpisodeClock

@[expose] public section

namespace StarHeight
namespace EpisodeClock

open OAI.GeneralizedStarHeight
open Finset

def timeAt (speed : ℝ) (t : ℤ) : UnitAddCircle := (((t : ℝ) * speed : ℝ) : UnitAddCircle)

private theorem norm_add_le_of_dist (z x y : UnitAddCircle) :
    ‖z + x‖ ≤ ‖z + y‖ + dist x y := by
  rw [dist_eq_norm, show z + x = (z + y) + (x - y) by abel]
  exact norm_add_le _ _

private theorem circle_separation (A O : Finset ℤ) (hO : ∀ u ∈ O, u ≠ 0) :
    ∃ speed ε : ℝ, 0 < speed ∧ speed < 1 ∧ 0 < ε ∧
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 16 * ε < dist (timeAt speed p) (timeAt speed q)) ∧
      (∀ u ∈ O, 8 * ε < ‖timeAt speed u‖) := by
  classical
  let D : ℝ := 2 * (∑ u ∈ A ∪ O, |(u : ℝ)|) + 1
  have hsum : 0 ≤ ∑ u ∈ A ∪ O, |(u : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hD : 0 < D := by dsimp [D]; linarith
  let speed := 1 / (4 * D)
  have hspeed : 0 < speed := by dsimp [speed]; positivity
  have hsd : speed * D = 1 / 4 := by dsimp [speed]; field_simp
  have hnorm (x : ℤ) (hx : |(x : ℝ)| ≤ D) :
      ‖timeAt speed x‖ = |(x : ℝ)| * speed := by
    unfold timeAt
    rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr, abs_mul, abs_of_pos hspeed]
    rw [abs_mul, abs_of_pos hspeed, mul_comm]
    linarith [mul_le_mul_of_nonneg_left hx hspeed.le]
  have hlower (x : ℤ) (hx : x ≠ 0) : (1 : ℝ) ≤ |(x : ℝ)| := by
    rcases lt_or_gt_of_ne hx with hh | hh
    · rw [abs_of_neg (by exact_mod_cast hh)]
      have hx' : x ≤ -1 := by omega
      have hR : (x : ℝ) ≤ -1 := by exact_mod_cast hx'
      linarith
    · rw [abs_of_pos (by exact_mod_cast hh)]
      exact_mod_cast (show 1 ≤ x by omega)
  refine ⟨speed, speed / 32, hspeed, ?_, by positivity, ?_, ?_⟩
  · dsimp [speed]
    apply (div_lt_iff₀ (by positivity : 0 < 4 * D)).mpr
    dsimp [D]
    linarith
  · intro p hp q hq hpq
    have hp' : |(p : ℝ)| ≤ ∑ u ∈ A ∪ O, |(u : ℝ)| :=
      Finset.single_le_sum (f := fun i : ℤ => |(i : ℝ)|) (fun i _ => abs_nonneg (i : ℝ)) (Finset.mem_union_left O hp)
    have hq' : |(q : ℝ)| ≤ ∑ u ∈ A ∪ O, |(u : ℝ)| :=
      Finset.single_le_sum (f := fun i : ℤ => |(i : ℝ)|) (fun i _ => abs_nonneg (i : ℝ)) (Finset.mem_union_left O hq)
    have hb : |((p - q : ℤ) : ℝ)| ≤ D := by
      push_cast
      dsimp [D]
      linarith [abs_sub_le (p : ℝ) 0 (q : ℝ), show |(p : ℝ) - 0| = |(p : ℝ)| by simp,
        show |(0 : ℝ) - q| = |(q : ℝ)| by simp]
    have he : timeAt speed p - timeAt speed q = timeAt speed (p - q) := by
      simp [timeAt, sub_mul]
    rw [dist_eq_norm, he, hnorm _ hb]
    linarith [mul_le_mul_of_nonneg_right (hlower _ (sub_ne_zero.mpr hpq)) hspeed.le]
  · intro u hu
    have hsub : |(u : ℝ)| ≤ ∑ k ∈ A ∪ O, |(k : ℝ)| :=
      Finset.single_le_sum (f := fun i : ℤ => |(i : ℝ)|) (fun i _ => abs_nonneg (i : ℝ)) (Finset.mem_union_right A hu)
    have hu' : |(u : ℝ)| ≤ D := by dsimp [D]; linarith
    rw [hnorm _ hu']
    linarith [mul_le_mul_of_nonneg_right (hlower _ (hO u hu)) hspeed.le]

private theorem card_budget_violations {P Q : Type*} [Fintype P] [Fintype Q] [Nonempty Q]
    (f : P → Finset Q) (K : ℕ)
    (hK : ∀ q, (failures (fun p => q ∉ f p)).card ≤ K) :
    (failures (fun p => WithinBudget (f p))).card ≤ 128 * K := by
  classical
  let D := failures (fun p => WithinBudget (f p))
  have hD (p) (hp : p ∈ D) : Fintype.card Q ≤ 128 * (f p).card := by
    have hp' : ¬ WithinBudget (f p) := (mem_failures (test := fun p => WithinBudget (f p))).mp hp
    exact (Nat.lt_of_not_ge hp').le
  have hsum₁ : D.card * Fintype.card Q ≤ ∑ p ∈ D, 128 * (f p).card := by
    rw [← Finset.sum_const_nat (f := fun _ : P => Fintype.card Q) (s := D) (fun _ _ => rfl)]
    exact Finset.sum_le_sum hD
  have hsum₂ : ∑ p ∈ D, 128 * (f p).card ≤ ∑ p, 128 * (f p).card :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D) fun _ _ _ => Nat.zero_le _
  have hsum₃ : ∑ p : P, (f p).card ≤ Fintype.card Q * K := by
    calc
      _ = ∑ p : P, ∑ q : Q, if q ∈ f p then 1 else 0 := by simp
      _ = ∑ q : Q, (failures (fun p : P => q ∉ f p)).card := by
        rw [Finset.sum_comm]
        simp [failures]
      _ ≤ ∑ _q : Q, K := Finset.sum_le_sum fun q _ => hK q
      _ = _ := by simp
  refine Nat.le_of_mul_le_mul_right (c := Fintype.card Q) ?_ Fintype.card_pos
  calc
    D.card * Fintype.card Q ≤ ∑ p : P, 128 * (f p).card := hsum₁.trans hsum₂
    _ ≤ 128 * (Fintype.card Q * K) := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ hsum₃
    _ = _ := by ring

section Batch

variable {P : Type*} [Fintype P] [DecidableEq P]

abbrev netSize : ℕ := 4000001

abbrev SizeNet (P : Type*) [DecidableEq P] := {s : Finset P // s.card = netSize}

abbrev BatchIndex (P : Type*) [DecidableEq P] := Option (SizeNet P × Bool)

theorem card_batchIndex : Fintype.card (BatchIndex P) = 2 * Fintype.card (SizeNet P) + 1 := by
  simp [Nat.mul_comm]

omit [Fintype P] in
private theorem exists_batch_speed (u : P → ℤ) (hu : Function.Injective u) :
    ∃ v : BatchIndex P → ℝ, (∀ c, 0 ≤ v c ∧ v c < 1) ∧ v none = 0 ∧
      ∀ (D : Finset P), D.card = netSize →
        ∃ c : BatchIndex P, ∀ z : UnitAddCircle, ∃ p ∈ D, ‖z + timeAt (v c) (u p)‖ < 1 / 400 := by
  classical
  have hv (D : SizeNet P) : ∃ v : ℝ, 0 ≤ v ∧ v < 1 ∧
      ∀ z : UnitAddCircle, ∃ p ∈ D.1, ‖z + timeAt v (u p)‖ < 1 / 400 := by
    obtain ⟨v, h₀, h₁, hnet⟩ := exists_integer_circle_net (D.1.image u) (by
      rw [Finset.card_image_of_injective _ hu, D.2])
    refine ⟨v, h₀, h₁, fun z => ?_⟩
    obtain ⟨x, hx, hx'⟩ := hnet z
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨p, hp, hx'⟩
  choose v hv₀ hv₁ hV using hv
  refine ⟨fun c => c.elim 0 (fun d => v d.1), ?_, rfl,
    fun D hD => ⟨some (⟨D, hD⟩, false), hV ⟨D, hD⟩⟩⟩
  intro c
  cases c with
  | none => simp
  | some d => exact ⟨hv₀ d.1, hv₁ d.1⟩

end Batch


abbrev ClockIndex (T C : Type*) := Partition T ⊕ (Partition T × C)

structure Specification (T C : Type*) [Fintype T] [DecidableEq T] [Fintype C]
    (A O : Finset ℤ) where
  I : T → Set (Vector T C)
  J : T → Set (Vector T C)
  W : Set (Vector T C)
  speed : ClockIndex T C → ℝ
  radius : ℝ
  tolerance : ℝ
  radius_pos : 0 < radius
  tolerance_pos : 0 < tolerance
  speed_bounds : ∀ c, 0 ≤ speed c ∧ speed c < 1
  graph : ∀ z,
    (∀ a b, (∃ i ∈ I a, ∃ j ∈ J b, i + j = z) → a = b) ∨
      ∃ a b, a ≠ b ∧ (∃ i ∈ I a, ∃ j ∈ J b, i + j = z) ∧
        ∀ c d, (∃ i ∈ I c, ∃ j ∈ J d, i + j = z) → c = a ∧ d = b
  interior : ∀ z ∉ W, ∀ a, ∃ i, ∀ x, dist x i < radius → x ∈ I a ∧ z - x ∈ J a
  count : ∀ speed', (∀ c, |speed' c - speed c| < tolerance) →
    ∀ z, (failures (fun u : A => z + PeriodicClock.speedMap speed' u.1 ∉ W)).card ≤ 128 * netSize
  avoided : ∀ speed', (∀ c, |speed' c - speed c| < tolerance) →
    ∀ t ∈ O, PeriodicClock.speedMap speed' t ∉ W

set_option maxHeartbeats 800000 in
/-- The sparse clock, with a uniform bound on bad integer translates and an open choice of speed. -/
theorem exists_sparse_clock (T : Type*) [Fintype T] [DecidableEq T]
    (A O : Finset ℤ) (hO : ∀ o ∈ O, o ≠ 0) :
    Nonempty (Specification T (BatchIndex (↥A)) A O) := by
  classical
  let P := ↥A
  let C := BatchIndex P
  let s := Fintype.card (SizeNet P)
  obtain ⟨speedA, ε, hsA₀, hsA₁, hε, hsepA, havoidA⟩ := circle_separation A O hO
  obtain ⟨speedB, hsB, hzero, hnet⟩ := exists_batch_speed (Subtype.val : P → ℤ) Subtype.val_injective
  let speed : ClockIndex T C → ℝ := Sum.elim (fun _ => speedA) (fun pc => speedB pc.2)
  let τ := min ε (1 / 400 : ℝ)
  let D : ℝ := (∑ u ∈ A ∪ O, |(u : ℝ)|) + 1
  let δ := τ / D
  let ρ := min (ε / 2) (min (1 / 96 : ℝ) (1 / 400))
  have hτ : 0 < τ := lt_min hε (by norm_num)
  have hD : 0 < D := by
    dsimp [D]
    linarith [Finset.sum_nonneg (fun u (_ : u ∈ A ∪ O) => abs_nonneg (u : ℝ))]
  have hδ : 0 < δ := div_pos hτ hD
  have hρ : 0 < ρ := lt_min (half_pos hε) (lt_min (by norm_num) (by norm_num))
  have hPerturb (w : ClockIndex T C → ℝ) (hw : ∀ c, |w c - speed c| < δ)
      (u : ℤ) (hu : u ∈ A ∪ O) (c : ClockIndex T C) :
      dist (timeAt (w c) u) (timeAt (speed c) u) < τ := by
    have huD : |(u : ℝ)| ≤ D := by
      dsimp [D]
      linarith [Finset.single_le_sum (f := fun i : ℤ => |(i : ℝ)|) (fun i _ => abs_nonneg (i : ℝ)) hu]
    apply (PeriodicClock.dist_coordinate_le w speed u c).trans_lt
    calc
      _ ≤ D * |w c - speed c| := mul_le_mul_of_nonneg_right huD (abs_nonneg _)
      _ < D * δ := mul_lt_mul_of_pos_left (hw c) hD
      _ = τ := by dsimp [δ]; field_simp
  refine ⟨{
    I := allowedI ε s
    J := allowedJ ε s
    W := badTotals ε
    speed := speed
    radius := ρ
    tolerance := δ
    radius_pos := hρ
    tolerance_pos := hδ
    speed_bounds := ?_
    graph := ?_
    interior := ?_
    count := ?_
    avoided := ?_ }⟩
  · rintro (b | ⟨b, c⟩)
    · exact ⟨hsA₀.le, hsA₁⟩
    · exact hsB c
  · intro z
    exact EpisodeClock.graph_alternative hε s card_batchIndex z
  · intro z hz a
    exact EpisodeClock.clock_ball hε hρ (min_le_left _ _)
      ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _)) s card_batchIndex z a hz
  · intro w hw z
    let fA (p : P) := badFirst ε (z + PeriodicClock.speedMap w p.1)
    let fB (p : P) := badBatch (z + PeriodicClock.speedMap w p.1)
    have hA (q : Partition T) : (failures (fun p : P => q ∉ fA p)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro p hp p' hp'
      by_contra hne
      have hne' : p.1 ≠ p'.1 := fun he => hne (Subtype.ext he)
      have hbad (r : P) (hr : r ∈ failures (fun p : P => q ∉ fA p)) :
          ‖z (Sum.inl q) + timeAt (w (Sum.inl q)) r.1‖ ≤ 6 * ε := by
        have hr' : q ∈ fA r := by simpa only [mem_failures, not_not] using hr
        change q ∈ failures (fun b => 6 * ε < ‖z (Sum.inl b) + timeAt (w (Sum.inl b)) r.1‖) at hr'
        exact le_of_not_gt ((mem_failures (test := fun b =>
          6 * ε < ‖z (Sum.inl b) + timeAt (w (Sum.inl b)) r.1‖)).mp hr')
      let zq := z (Sum.inl q)
      have hsmall (r : P) (hr : r ∈ failures (fun p : P => q ∉ fA p)) :
          ‖zq + timeAt speedA r.1‖ < 7 * ε := by
        have hnear := hPerturb w hw r.1 (Finset.mem_union_left O r.2) (Sum.inl q)
        have hnear' : dist (timeAt speedA r.1) (timeAt (w (Sum.inl q)) r.1) < ε := by
          rw [dist_comm (timeAt speedA r.1)]
          exact hnear.trans_le (min_le_left _ _)
        linarith [norm_add_le_of_dist zq (timeAt speedA r.1) (timeAt (w (Sum.inl q)) r.1), hbad r hr]
      have hsub : dist (timeAt speedA p.1) (timeAt speedA p'.1) =
          ‖(zq + timeAt speedA p.1) - (zq + timeAt speedA p'.1)‖ := by
        rw [dist_eq_norm]
        congr 1
        abel
      have hsep := hsepA p.1 p.2 p'.1 p'.2 hne'
      rw [hsub] at hsep
      linarith [hsmall p hp, hsmall p' hp',
        norm_sub_le (zq + timeAt speedA p.1) (zq + timeAt speedA p'.1)]
    have hB (q : Partition T) : (failures (fun p : P => q ∉ fB p)).card ≤ netSize - 1 := by
      by_contra! hn
      obtain ⟨D', hD', hcard⟩ := Finset.exists_subset_card_eq
        (show netSize ≤ (failures (fun p : P => q ∉ fB p)).card by omega)
      obtain ⟨c, hc⟩ := hnet D' hcard
      obtain ⟨p, hp, hpθ⟩ := hc (z (Sum.inr (q, c)))
      have hp' : q ∈ fB p := by simpa only [mem_failures, not_not] using hD' hp
      let tests (q : Partition T) := ∃ c : C,
        ‖z (Sum.inr (q, c)) + timeAt (w (Sum.inr (q, c))) p.1‖ ≤ 1 / 200
      have hbad : ¬ tests q := (mem_failures (test := tests)).mp hp'
      apply hbad
      refine ⟨c, ?_⟩
      have hcl := (hPerturb w hw p.1 (Finset.mem_union_left O p.2) (Sum.inr (q, c))).trans_le
        (min_le_right _ _)
      change dist (timeAt (w (Sum.inr (q, c))) p.1) (timeAt (speedB c) p.1) < 1 / 400 at hcl
      have hh := norm_add_le_of_dist (z (Sum.inr (q, c))) (timeAt (w (Sum.inr (q, c))) p.1)
        (timeAt (speedB c) p.1)
      linarith
    have hsub : failures (fun p : P => z + PeriodicClock.speedMap w p.1 ∉ badTotals ε) ⊆
        failures (fun p => WithinBudget (fA p)) ∪ failures (fun p => WithinBudget (fB p)) := by
      intro p hp
      simp only [mem_failures, not_not, badTotals, Set.mem_ofPred_eq] at hp
      simpa only [Finset.mem_union, mem_failures, fA, fB] using hp
    have hcard := Finset.card_le_card hsub
    have hU := Finset.card_union_le (failures (fun p => WithinBudget (fA p)))
      (failures (fun p => WithinBudget (fB p)))
    have h₁ := card_budget_violations fA 1 hA
    have h₂ := card_budget_violations fB (netSize - 1) hB
    exact hcard.trans (hU.trans ((Nat.add_le_add h₁ h₂).trans_eq (by norm_num [netSize])))
  · intro w hw t ht
    have hfirst (q : Partition T) : 6 * ε < ‖timeAt (w (Sum.inl q)) t‖ := by
      have hnear := (hPerturb w hw t (Finset.mem_union_right A ht) (Sum.inl q)).trans_le (min_le_left _ _)
      have hsmall := norm_add_le_of_dist (0 : UnitAddCircle) (timeAt speedA t) (timeAt (w (Sum.inl q)) t)
      have hsep := havoidA t ht
      rw [zero_add, zero_add, dist_comm] at hsmall
      change dist (timeAt (w (Sum.inl q)) t) (timeAt speedA t) < ε at hnear
      linarith
    have hbatch (q : Partition T) : ‖timeAt (w (Sum.inr (q, none))) t‖ ≤ 1 / 200 := by
      have hnear := (hPerturb w hw t (Finset.mem_union_right A ht) (Sum.inr (q, none))).trans_le
        (min_le_right _ _)
      change dist (timeAt (w (Sum.inr (q, none))) t) (timeAt (speedB none) t) < 1 / 400 at hnear
      have hzero' : timeAt (speedB none) t = 0 := by simp [timeAt, hzero]
      rw [hzero', dist_zero_right] at hnear
      exact hnear.le.trans (by norm_num : (1 : ℝ) / 400 ≤ 1 / 200)
    have hfirst' : badFirst ε (PeriodicClock.speedMap w t) = ∅ := by
      ext q
      simp only [badFirst, mem_failures, Finset.notMem_empty, iff_false, not_not]
      exact hfirst q
    have hbatch' : badBatch (PeriodicClock.speedMap w t) = ∅ := by
      ext q
      simp only [badBatch, mem_failures, Finset.notMem_empty, iff_false, not_not]
      exact ⟨none, hbatch q⟩
    simp [badTotals, hfirst', hbatch', WithinBudget]

end EpisodeClock
end StarHeight
