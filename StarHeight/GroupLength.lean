module

public import StarHeight.GroupLengthTower
public import StarHeight.GroupLengthArithmetic

@[expose] public section

namespace StarHeight.CountTower

open List
open scoped Computability

universe u
variable {α A : Type u} {R bmax b : ℕ}
variable (T : CountTower α R A) (B : Language A)

private theorem rotated_length {β : Type*} {v w : List β} (h : v.IsRotated w) :
    v.length = w.length := by
  obtain ⟨k, rfl⟩ := h
  simp

/-- The possible numbers of completed final-code words in a canonical cyclic parsing. -/
theorem recorded_counts (hv : T.Valid bmax) (hB : IsPrefixCode B)
    (hLen : ∀ w ∈ B, w.length ≤ b) (u : List α) :
    ∃ Q : List ℕ, Q.length ≤ (max 1 bmax) ^ T.depth * max 1 b ∧
      (∀ q ∈ Q, 0 < q ∧ q ≤ u.length) ∧
      ∀ v : List (Codeword B), v ≠ [] → (T.wordRep (decode B v)).IsRotated u → v.length ∈ Q := by
  classical
  obtain ⟨V, hV, hVcover⟩ := T.cyclic_representatives hv u
  let n := max 1 b
  have hn : 0 < n := by dsimp [n]; omega
  have hLen' : ∀ w ∈ B, w.length ≤ n := fun w hw => (hLen w hw).trans (le_max_right _ _)
  choose D hD hDcover using fun w : List A => cyclic_decode_representatives hB hn hLen' w
  let all := V.flatMap fun w => (D w).map List.length
  let Q := all.filter (fun q => decide (0 < q ∧ q ≤ u.length))
  have hAll : all.length ≤ V.length * n := length_flatMap_le_mul V _ n
    (fun w _ => by simpa only [List.length_map] using hD w)
  refine ⟨Q, (List.length_filter_le _ _).trans (hAll.trans (Nat.mul_le_mul_right _ hV)), ?_, ?_⟩
  · intro q hq
    exact of_decide_eq_true (List.mem_filter.mp hq).2
  · intro v hv hrot
    obtain ⟨w, hw, hrot'⟩ := hVcover (decode B v) hrot
    obtain ⟨r, hr, hrot''⟩ := hDcover w v hrot'
    have hlen : v.length = r.length := rotated_length hrot''
    have hsize : v.length ≤ u.length := by
      rw [← rotated_length hrot]
      exact (decode_length_lower hB v).trans (T.wordRep_length_lower (decode B v))
    refine List.mem_filter.mpr ⟨?_, decide_eq_true ⟨List.length_pos_of_ne_nil hv, hsize⟩⟩
    exact List.mem_flatMap.mpr ⟨w, hw, List.mem_map.mpr ⟨r, hr, hlen.symm⟩⟩

/-- A uniform bound for the grouping length, in terms of the tower depth,
the intermediate and final word bounds, and the common cutoff. -/
def groupLengthBound (m d bmax b R : ℕ) : ℕ :=
  m * (2 * ((d * max 1 b * (max 1 bmax) ^ d) *
    (d * (Nat.log 2 (max 1 bmax) + Nat.log 2 (R + 1) + 2))) + 4)

private theorem expansionBase_le_pow (bmax R : ℕ) :
    expansionBase bmax R ≤ 2 ^ (Nat.log 2 (max 1 bmax) + Nat.log 2 (R + 1) + 2) := by
  have h₁ := (Nat.lt_pow_succ_log_self (b := 2) (by decide) (max 1 bmax)).le
  have h₂ := (Nat.lt_pow_succ_log_self (b := 2) (by decide) (R + 1)).le
  have h := Nat.mul_le_mul h₁ h₂
  rw [← pow_add] at h
  have he : (Nat.log 2 (max 1 bmax)).succ + (Nat.log 2 (R + 1)).succ =
      Nat.log 2 (max 1 bmax) + Nat.log 2 (R + 1) + 2 := by omega
  rwa [he] at h

/-- A bounded multiple of the desired modulus prevents any
nonempty sequence of full groups from entering an earlier skipped rotation class. -/
theorem exists_group_length (hv : T.Valid bmax) (hB : IsPrefixCode B)
    (hLen : ∀ w ∈ B, w.length ≤ b) {m : ℕ} (hm : 0 < m) :
    ∃ ℓ, 0 < ℓ ∧ m ∣ ℓ ∧ ℓ ≤ groupLengthBound m T.depth bmax b R ∧
      ∀ v : List (Codeword B), v ≠ [] → ℓ ∣ v.length →
        ∀ u ∈ T.skippedReps, ¬ (T.wordRep (decode B v)).IsRotated u := by
  classical
  choose C hC hCpos hCcover using fun u : List α => T.recorded_counts B hv hB hLen u
  let all := T.skippedReps.flatMap C
  let Q := all.toFinset
  let d := T.depth
  let k := d * (Nat.log 2 (max 1 bmax) + Nat.log 2 (R + 1) + 2)
  let n := d * max 1 b * (max 1 bmax) ^ d
  have hAll : all.length ≤ n := by
    have h := length_flatMap_le_mul T.skippedReps C _ (fun u _ => hC u)
    rw [skippedReps_length] at h
    exact h.trans_eq (by dsimp [d, n]; ac_rfl)
  have hQ : Q.card ≤ n := (List.toFinset_card_le all).trans hAll
  have hRec {q : ℕ} (hq : q ∈ Q) : ∃ u ∈ T.skippedReps, q ∈ C u :=
    List.mem_flatMap.mp (List.mem_toFinset.mp hq)
  have hpos : ∀ q ∈ Q, 0 < q := by
    intro q hq
    obtain ⟨u, _, hu⟩ := hRec hq
    exact (hCpos u q hu).1
  have hBound : ∀ q ∈ Q, q ≤ 2 ^ k := by
    intro q hq
    obtain ⟨u, hu, hq'⟩ := hRec hq
    calc
      q ≤ u.length := (hCpos u q hq').2
      _ ≤ expansionBase bmax R ^ d := T.skipped_length_upper hv u hu
      _ ≤ (2 ^ (Nat.log 2 (max 1 bmax) + Nat.log 2 (R + 1) + 2)) ^ d :=
        Nat.pow_le_pow_left (expansionBase_le_pow bmax R) _
      _ = 2 ^ k := by rw [← pow_mul, Nat.mul_comm]
  have hprod : (∏ q ∈ Q, q) ≤ 2 ^ (n * k) := calc
    _ ≤ ∏ _q ∈ Q, 2 ^ k := Finset.prod_le_prod hBound
    _ = 2 ^ (Q.card * k) := by rw [Finset.prod_const, ← pow_mul, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hQ)
  obtain ⟨ℓ, hp, hd, hb, havoid⟩ := exists_bounded_group_length Q hpos (n * k) hprod hm
  refine ⟨ℓ, hp, hd, hb, fun v hv' hd' u hu hrot => ?_⟩
  have hq : v.length ∈ Q := List.mem_toFinset.mpr (List.mem_flatMap.mpr
    ⟨u, hu, hCcover u v hv' hrot⟩)
  exact havoid _ hq hd'


end StarHeight.CountTower
