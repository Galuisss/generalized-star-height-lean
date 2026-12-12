module

public import OAI.Computability.StarHeight.EndSearch

@[expose] public section

namespace StarHeight
namespace EpisodeLocal

open OAI.GeneralizedStarHeight
open Finset
open scoped Classical

noncomputable def returnedPositions {ι : Type*} (s : Finset ι) (f : ι → Option ℤ) : Finset ℤ :=
  s.biUnion fun i => (f i).toList.toFinset

@[simp] theorem mem_returnedPositions {ι : Type*} {s : Finset ι} {f : ι → Option ℤ} {m : ℤ} :
    m ∈ returnedPositions s f ↔ ∃ i ∈ s, f i = some m := by
  simp [returnedPositions, Option.mem_toList]

/-- A fixed left reference selects at most three nonempty values among nearby origins. -/
theorem left_reference_count {ι : Type*} (s : Finset ι) {S : Set ℤ} {d h z : ℤ}
    (δ : ι → ℤ) (hS : MarkerSearch.Separated S d) (hd : 0 < d)
    (hdiam : 2 * h < d) (hδ : ∀ i ∈ s, |δ i| ≤ h) :
    (returnedPositions s (fun i => MarkerSearch.search S (z + δ i - d) (z + δ i + d))).card ≤ 3 := by
  apply MarkerSearch.interval_card (l := z - h - d) (r := z + h + d) _ 3 hS hd (by omega)
  intro m hm
  obtain ⟨i, hi, he⟩ := mem_returnedPositions.mp hm
  obtain ⟨⟨hm, hlo, _⟩, hhi⟩ := MarkerSearch.search_some.mp he
  obtain ⟨hdlo, hdhi⟩ := abs_le.mp (hδ i hi)
  exact ⟨hm, by omega, by omega⟩

/-- The variable-width reference selects one value in the common interior and at most
one more at each end. -/
theorem right_reference_count {ι : Type*} (s : Finset ι) {S : Set ℤ} {B w a h z d : ℤ}
    (δ : ι → ℤ) (hS : MarkerSearch.Separated S d) (hB : 0 < B) (hw : 0 ≤ w)
    (hlen : 2 * h + (B - 1) * w < d) (hδ : ∀ i ∈ s, |δ i| ≤ h) :
    (returnedPositions s (fun i => EndSearch.search S B w a (z + δ i))).card ≤ 3 := by
  classical
  let R := returnedPositions s (fun i => EndSearch.search S B w a (z + δ i))
  let L := R.filter (fun m => m < z + h - a)
  let U := R.filter (fun m => z - h + a < m)
  let I := R.filter (fun m => z + h - a ≤ m ∧ m ≤ z - h + a)
  have hr (m : ℤ) (hm : m ∈ R) :
      m ∈ S ∧ z - h - (a + (B - 1) * w) ≤ m ∧ m ≤ z + h + (a + (B - 1) * w) := by
    obtain ⟨i, hi, he⟩ := mem_returnedPositions.mp hm
    have hk := ((EndSearch.search_some hB hw).mp he).1
    have hki := abs_le.mp (hk.2.trans (EndSearch.width_bounds hB hw).2)
    have hdi := abs_le.mp (hδ i hi)
    exact ⟨hk.1, by omega, by omega⟩
  have hl : L.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx, hxl⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, hyl⟩ := Finset.mem_filter.mp hy
    exact MarkerSearch.separated_interval_unique hS
      (l := z - h - (a + (B - 1) * w)) (r := z + h - a) (by omega)
      (hr x hx).1 (hr y hy).1 (hr x hx).2.1 hxl.le (hr y hy).2.1 hyl.le
  have hu : U.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx, hxu⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, hyu⟩ := Finset.mem_filter.mp hy
    exact MarkerSearch.separated_interval_unique hS
      (l := z - h + a) (r := z + h + (a + (B - 1) * w)) (by omega)
      (hr x hx).1 (hr y hy).1 hxu.le (hr x hx).2.2 hyu.le (hr y hy).2.2
  have hI : I.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx, hxi⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, hyi⟩ := Finset.mem_filter.mp hy
    obtain ⟨j, hj, hx'⟩ := mem_returnedPositions.mp hx
    obtain ⟨k, hk, hy'⟩ := mem_returnedPositions.mp hy
    have hel (m : ℤ) (hm : m ∈ S) (hmi : z + h - a ≤ m ∧ m ≤ z - h + a) (i : ι) (hi : i ∈ s) :
        EndSearch.Eligible S B w a (z + δ i) m := by
      refine ⟨hm, ?_⟩
      have hdi := abs_le.mp (hδ i hi)
      have hmi' : |m - (z + δ i)| ≤ a := abs_le.mpr ⟨by omega, by omega⟩
      exact hmi'.trans (EndSearch.width_bounds hB hw).1
    exact le_antisymm
      (((EndSearch.search_some hB hw).mp hx').2 y (hel y (hr y hy).1 hyi j hj))
      (((EndSearch.search_some hB hw).mp hy').2 x (hel x (hr x hx).1 hxi k hk))
  have hsub : R ⊆ L ∪ I ∪ U := by
    intro m hm
    have hor : m < z + h - a ∨ (z + h - a ≤ m ∧ m ≤ z - h + a) ∨ z - h + a < m := by omega
    simpa [L, I, U, hm, or_assoc] using hor
  have h₁ := Finset.card_union_le L I
  have h₂ := Finset.card_union_le (L ∪ I) U
  have h₃ := Finset.card_le_card hsub
  change R.card ≤ 3
  omega

structure Window where
  markers : Set ℤ
  center : ℤ
  left : ℤ → ℤ
  right : ℤ → ℤ
  span : ℤ
  extension : ℤ

structure Window.Spacing (W : Window) (B H : ℤ) : Prop where
  span_nonneg : 0 ≤ W.span
  separated : ∃ d L : ℤ,
    MarkerSearch.Separated W.markers d ∧ 2 * (H + L) + 2 * W.span < d ∧
      (∀ u, 0 ≤ u → u < B → 0 ≤ W.left u ∧ W.left u ≤ L) ∧
      (∀ u v, 0 ≤ u → u < B → 0 ≤ v → v < B → u ≠ v →
        2 * (H + W.span) < |W.left u - W.left v|) ∧
      (∀ u v, 0 ≤ u → u < B → 0 ≤ v → v < B → u ≠ v →
        2 * (H + max W.extension W.span) < |W.right u - W.right v|)

def Window.Fault (W : Window) (t u : ℤ) : Prop :=
  MarkerSearch.InnerFailure W.markers (t + W.center + W.left u)
    (W.right u - W.left u) W.span W.extension

private theorem Window.card_faults_at_reference {ι : Type*} (W : Window) (s : Finset ι)
    {B H t m : ℤ} (δ : ι → ℤ) (hB : 0 < B) (hW : W.Spacing B H)
    (hδ : ∀ i ∈ s, |δ i| ≤ H)
    (hmod : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ i % B ≠ δ j % B) :
    (s.filter fun i => W.Fault (t + δ i) ((m - (t + δ i)) % B)).card ≤ 3 := by
  classical
  obtain ⟨d, L, hd, hℓ, hband, hl, hr⟩ := hW.separated
  let u (i : ι) := (m - (t + δ i)) % B
  have hu₀ (i) : 0 ≤ u i := Int.emod_nonneg _ hB.ne'
  have hu₁ (i) : u i < B := Int.emod_lt_of_pos _ hB
  have hune (i j) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) : u i ≠ u j := by
    intro he
    have hh := (show Int.ModEq B (m - (t + δ i)) (m - (t + δ j)) from he).sub_left (m - t)
    apply hmod i hi j hj hij
    change Int.ModEq B (δ i) (δ j)
    convert hh using 1 <;> ring
  let start (i : ι) := δ i + W.left (u i)
  let width (i : ι) := W.right (u i) - W.left (u i)
  have hstart (i) (hi : i ∈ s) : |start i| ≤ H + L := by
    have hn := abs_le.mp (hδ i hi)
    have hl' := hband (u i) (hu₀ i) (hu₁ i)
    apply abs_le.mpr
    dsimp only [start]
    omega
  have hgap (i j) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) : |δ i - δ j| ≤ 2 * H := by
    have hi' := abs_le.mp (hδ i hi)
    have hj' := abs_le.mp (hδ j hj)
    exact abs_le.mpr ⟨by omega, by omega⟩
  have hl' (i) (hi : i ∈ s) (j) (hj : j ∈ s) (hne : i ≠ j) :
      2 * W.span < |start i - start j| := by
    have hbig := hl (u i) (u j) (hu₀ i) (hu₁ i) (hu₀ j) (hu₁ j) (hune i j hi hj hne)
    have hdiff : W.left (u i) - W.left (u j) = (start i - start j) - (δ i - δ j) := by
      dsimp [start]
      ring
    rw [hdiff] at hbig
    linarith [abs_sub (start i - start j) (δ i - δ j), hgap i j hi hj hne]
  have hr' (i) (hi : i ∈ s) (j) (hj : j ∈ s) (hne : i ≠ j) :
      2 * max W.extension W.span <
        |((t + W.center) + start i + width i) - ((t + W.center) + start j + width j)| := by
    have hbig := hr (u i) (u j) (hu₀ i) (hu₁ i) (hu₀ j) (hu₁ j) (hune i j hi hj hne)
    let v := ((t + W.center) + start i + width i) - ((t + W.center) + start j + width j)
    have he : W.right (u i) - W.right (u j) = v - (δ i - δ j) := by
      dsimp [v, start, width]
      ring
    rw [he] at hbig
    change _ < |v|
    linarith [abs_sub v (δ i - δ j), hgap i j hi hj hne]
  have hf := MarkerSearch.innerFailure_card s (z := t + W.center) start width hd hW.span_nonneg
    hℓ hstart hl' hr'
  have he : (fun i => W.Fault (t + δ i) (u i)) =
      (fun i => MarkerSearch.InnerFailure W.markers ((t + W.center) + start i)
        (width i) W.span W.extension) := by
    funext i
    unfold Window.Fault
    rw [show t + δ i + W.center + W.left (u i) = (t + W.center) + start i by
      dsimp only [start]
      ring]
  change (s.filter (fun i => W.Fault (t + δ i) (u i))).card ≤ 3
  simpa only [he] using hf

structure References where
  leftMarkers : Set ℤ
  leftCenter : ℤ
  leftSpacing : ℤ
  rightMarkers : Set ℤ
  rightCenter : ℤ
  rightWidth : ℤ
  rightSlope : ℤ
  rightSpacing : ℤ
  rightSpan : ℤ

noncomputable def References.left (R : References) (t : ℤ) : Option ℤ :=
  MarkerSearch.search R.leftMarkers (t + R.leftCenter - R.leftSpacing)
    (t + R.leftCenter + R.leftSpacing)

noncomputable def References.right (R : References) (B t : ℤ) : Option ℤ :=
  EndSearch.search R.rightMarkers B R.rightSlope R.rightWidth (t + R.rightCenter)

noncomputable def References.select (R : References) (B t : ℤ) : Option ℤ :=
  match R.left t with
  | none => R.right B t
  | some m => some m

def References.Unstable (R : References) (B t : ℤ) : Prop :=
  EndSearch.Unstable R.rightMarkers B R.rightSlope R.rightWidth (t + R.rightCenter) R.rightSpan

structure References.Spacing (R : References) (B H : ℤ) : Prop where
  left : MarkerSearch.Separated R.leftMarkers R.leftSpacing
  left_pos : 0 < R.leftSpacing
  left_diameter : 2 * H < R.leftSpacing
  right : MarkerSearch.Separated R.rightMarkers R.rightSpacing
  rightSpan_nonneg : 0 ≤ R.rightSpan
  rightSlope_gap : 2 * H + 2 * R.rightSpan < R.rightSlope
  right_bounds : 2 * H + (B - 1) * R.rightSlope + 2 * R.rightSpan < R.rightSpacing

def Fault {g : ℕ} (R : References) (ordinary : Fin (g + 1) → Window) (extra : Window)
    (B t : ℤ) : Prop :=
  R.Unstable B t ∨
    ∃ m, R.select B t = some m ∧
      ((∃ j, (ordinary j).Fault t ((m - t) % B)) ∨
        (R.left t ≠ none ∧ extra.Fault t ((m - t) % B)))

/-- At most the stated absolute number of origins have a local search fault. -/
theorem card_faults {ι : Type*} {g : ℕ} (s : Finset ι) (R : References)
    (ordinary : Fin (g + 1) → Window) (extra : Window) {B H t : ℤ} (δ : ι → ℤ)
    (hB : 0 < B) (hH : 0 ≤ H) (hR : R.Spacing B H)
    (hOrd : ∀ j, (ordinary j).Spacing B H) (hExtra : extra.Spacing B H)
    (hδ : ∀ i ∈ s, |δ i| ≤ H)
    (hmod : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ i % B ≠ δ j % B) :
    (s.filter fun i => Fault R ordinary extra B (t + δ i)).card ≤ 2 + 6 * (3 * (g + 1) + 3) := by
  classical
  let A := returnedPositions s (fun i => R.left (t + δ i))
  let U := returnedPositions s (fun i => R.right B (t + δ i))
  let D := returnedPositions s (fun i => R.select B (t + δ i))
  have hA : A.card ≤ 3 := by
    simpa only [A, References.left, add_right_comm] using
      left_reference_count s (z := t + R.leftCenter) δ hR.left hR.left_pos hR.left_diameter hδ
  have hslope : 0 ≤ R.rightSlope := by
    have := hR.rightSlope_gap
    have := hR.rightSpan_nonneg
    omega
  have hU : U.card ≤ 3 := by
    simpa only [U, References.right, add_right_comm] using
      right_reference_count s (z := t + R.rightCenter) δ hR.right hB hslope
        (by have := hR.right_bounds; have := hR.rightSpan_nonneg; omega) hδ
  have hD : D.card ≤ 6 := by
    have hd : D ⊆ A ∪ U := by
      intro m hm
      obtain ⟨i, hi, he⟩ := mem_returnedPositions.mp hm
      cases hl : R.left (t + δ i) with
      | none =>
        have hright : R.right B (t + δ i) = some m := by simpa [References.select, hl] using he
        exact Finset.mem_union_right _ (mem_returnedPositions.mpr ⟨i, hi, hright⟩)
      | some l =>
        have hleft : R.left (t + δ i) = some m := by
          have h : l = m := by simpa [References.select, hl] using he
          rw [hl, h]
        exact Finset.mem_union_left _ (mem_returnedPositions.mpr ⟨i, hi, hleft⟩)
    exact (Finset.card_le_card hd).trans ((Finset.card_union_le _ _).trans (by omega))
  let unstable := s.filter (fun i => R.Unstable B (t + δ i))
  have hUnstable : unstable.card ≤ 2 := by
    simpa only [unstable, References.Unstable, add_right_comm] using
      EndSearch.unstable_card s (z := t + R.rightCenter) δ hB hR.rightSlope_gap hslope hR.right
        hR.right_bounds hδ hmod
  let S (m : ℤ) := s.filter (fun i => R.select B (t + δ i) = some m)
  let hit (m : ℤ) (W : Window) := (S m).filter (fun i => W.Fault (t + δ i) ((m - (t + δ i)) % B))
  have hhit (m : ℤ) (W : Window) (hW : W.Spacing B H) : (hit m W).card ≤ 3 :=
    W.card_faults_at_reference (S m) δ hB hW
      (fun i hi => hδ i (Finset.mem_filter.mp hi).1)
      (fun i hi j hj => hmod i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
  let F (m : ℤ) := (Finset.univ.biUnion fun j => hit m (ordinary j)) ∪ hit m extra
  have hF (m : ℤ) : (F m).card ≤ 3 * (g + 1) + 3 := by
    have hreg := Finset.card_biUnion_le_card_mul Finset.univ (fun j => hit m (ordinary j)) 3
      (fun j _ => hhit m (ordinary j) (hOrd j))
    rw [Finset.card_univ, Fintype.card_fin, Nat.mul_comm] at hreg
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hreg (hhit m extra hExtra))
  have hsub : (s.filter fun i => Fault R ordinary extra B (t + δ i)) ⊆ unstable ∪ D.biUnion F := by
    intro i hi
    obtain ⟨hi, hu | ⟨m, hm, ho | ⟨_, he⟩⟩⟩ := Finset.mem_filter.mp hi
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hu⟩)
    · obtain ⟨j, hj⟩ := ho
      have hS : i ∈ S m := Finset.mem_filter.mpr ⟨hi, hm⟩
      have h₂ : i ∈ F m :=
        Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hS, hj⟩⟩)
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨m, mem_returnedPositions.mpr ⟨i, hi, hm⟩, h₂⟩)
    · have hS : i ∈ S m := Finset.mem_filter.mpr ⟨hi, hm⟩
      have h₂ : i ∈ F m := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS, he⟩)
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨m, mem_returnedPositions.mpr ⟨i, hi, hm⟩, h₂⟩)
  have hu := Finset.card_biUnion_le_card_mul D F _ (fun m _ => hF m)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add hUnstable (hu.trans (Nat.mul_le_mul_right _ hD))))

end EpisodeLocal
end StarHeight
