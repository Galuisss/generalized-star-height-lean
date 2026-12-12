module

public import Mathlib

@[expose] public section

namespace StarHeight
namespace EpisodeDeep

open Finset
open scoped Classical

/-- Being within a given distance of a multiple of the modulus. -/
def CloseMod (modulus radius x : ℤ) : Prop := ∃ k : ℤ, |x - k * modulus| ≤ radius

theorem CloseMod.mono {modulus r r' x : ℤ} (h : CloseMod modulus r x) (hr : r ≤ r') :
    CloseMod modulus r' x := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hk.trans hr⟩

theorem CloseMod.add {modulus r₁ r₂ x y : ℤ} (hx : CloseMod modulus r₁ x)
    (hy : CloseMod modulus r₂ y) : CloseMod modulus (r₁ + r₂) (x + y) := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  refine ⟨k + l, ?_⟩
  rw [show x + y - (k + l) * modulus = (x - k * modulus) + (y - l * modulus) by ring]
  exact (abs_add_le _ _).trans (add_le_add hk hl)

theorem CloseMod.sub {modulus r₁ r₂ x y : ℤ} (hx : CloseMod modulus r₁ x)
    (hy : CloseMod modulus r₂ y) : CloseMod modulus (r₁ + r₂) (x - y) := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  refine ⟨k - l, ?_⟩
  rw [show x - y - (k - l) * modulus = (x - k * modulus) - (y - l * modulus) by ring]
  exact (abs_sub _ _).trans (add_le_add hk hl)

theorem CloseMod.congr {modulus radius x y : ℤ} (h : x ≡ y [ZMOD modulus]) :
    CloseMod modulus radius x ↔ CloseMod modulus radius y := by
  have transfer (a b : ℤ) (he : a ≡ b [ZMOD modulus]) :
      CloseMod modulus radius a → CloseMod modulus radius b := by
    rintro ⟨k, hk⟩
    obtain ⟨l, hl⟩ := Int.modEq_iff_dvd.mp he
    refine ⟨k+l, ?_⟩
    have he' : b - (k + l) * modulus = a - k * modulus := by
      rw [show b = a + modulus * l by omega]
      ring
    rwa [he']
  exact ⟨transfer x y h, transfer y x h.symm⟩

theorem CloseMod.eq_of_far {modulus radius x y : ℤ} {Q : Finset ℤ}
    (hx : x ∈ Q) (hy : y ∈ Q) (ht : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ¬ CloseMod modulus (2 * radius) (a-b))
    {z : ℤ} (hx' : CloseMod modulus radius (z+x)) (hy' : CloseMod modulus radius (z+y)) : x = y := by
  by_contra hn
  apply ht x hx y hy hn
  simpa [two_mul] using hx'.sub hy'

/-- A separation bound on the tested residues lets at most one witness survive. -/
theorem card_close {ι : Type*} (S : Finset ι) (f : ι → ℤ) {modulus radius z : ℤ}
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ CloseMod modulus (2 * radius) (f a - f b)) :
    (S.filter fun i => CloseMod modulus radius (z + f i)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha, hva⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb, hvb⟩ := Finset.mem_filter.mp hb
  by_contra hn
  apply hsep a ha b hb hn
  simpa only [two_mul, add_sub_add_left_eq_sub] using hva.sub hvb

/-- A whole interval of alternative early offsets costs one deep index. -/
theorem card_close_with_offsets {ι : Type*} (S : Finset ι) (f : ι → ℤ)
    (P : Finset ℤ) {modulus radius width z : ℤ}
    (hspan : ∀ p ∈ P, ∀ q ∈ P, |p - q| ≤ width)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ CloseMod modulus (2 * radius + width) (f a - f b)) :
    (S.filter fun i => ∃ p ∈ P, CloseMod modulus radius (z + f i + p)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha, p, hp, hva⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb, q, hq, hvb⟩ := Finset.mem_filter.mp hb
  by_contra hn
  apply hsep a ha b hb hn
  have h : CloseMod modulus width (q-p) := ⟨0, by simpa using hspan q hq p hp⟩
  have hh := (hva.sub hvb).add h
  rw [show z + f a + p - (z + f b + q) + (q - p) = f a - f b by ring] at hh
  simpa only [two_mul] using hh

/-- The three tests of a wrong deep index cost at most two ordered pairs and the
exception count of the clock. -/
theorem false_pair_count {ι : Type*} (S : Finset (ι × ι)) (P : ι → ℤ) (W : ι × ι → Prop)
    (modN modL G D z : ℤ) (C : ℕ)
    (hN : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      ¬ CloseMod modN (2 * G) ((P a.2 - P a.1) - (P b.2 - P b.1)))
    (hL : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      ¬ CloseMod modL (2 * D) ((P a.2 - P a.1) - (P b.2 - P b.1)))
    (hW : (S.filter W).card ≤ C) :
    (S.filter fun p => CloseMod modN G (z + (P p.2 - P p.1)) ∨
      CloseMod modL D (z + (P p.2 - P p.1)) ∨ W p).card ≤ 2 + C := by
  let A := S.filter (fun p => CloseMod modN G (z + (P p.2 - P p.1)))
  let B := S.filter (fun p => CloseMod modL D (z + (P p.2 - P p.1)))
  have hA : A.card ≤ 1 := card_close S (fun p => P p.2 - P p.1) hN
  have hB : B.card ≤ 1 := card_close S (fun p => P p.2 - P p.1) hL
  have hsub : (S.filter fun p => CloseMod modN G (z + (P p.2 - P p.1)) ∨
      CloseMod modL D (z + (P p.2 - P p.1)) ∨ W p) ⊆ (A ∪ B) ∪ S.filter W := by
    intro p hp
    obtain ⟨hp, hA' | hB' | hW'⟩ := Finset.mem_filter.mp hp
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hA'⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hB'⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hW'⟩)
  have h₁ := Finset.card_le_card hsub
  have h₂ := Finset.card_union_le A B
  have h₃ := Finset.card_union_le (A ∪ B) (S.filter W)
  omega


variable {V : Type*} [AddCommGroup V]

def Retained (φ : ℤ →+ V) (W : Set V) (N ell G D L P : ℤ) (clockAdjustments : Finset ℤ)
    (cut disagreement adjusted : ℤ) : Prop :=
  CloseMod N G (disagreement - cut + P) ∨ CloseMod ell D (disagreement - cut + P) ∨
    ∃ c ∈ clockAdjustments, φ (adjusted - cut + P + c - L) ∈ W

/-- Adding any number of the intervening blocks preserves all three retention tests. -/
theorem retained_insert_blocks (φ : ℤ →+ V) (W : Set V) {N ell G D L P : ℤ}
    (hdiv : ell ∣ N) (hperiod : φ N = 0) (clockAdjustments : Finset ℤ)
    (cut disagreement adjusted j : ℤ) :
    Retained φ W N ell G D L P clockAdjustments (cut + j * N) disagreement adjusted ↔
      Retained φ W N ell G D L P clockAdjustments cut disagreement adjusted := by
  have hdd (m : ℤ) (hm : m ∣ N) :
      disagreement - (cut + j * N) + P ≡ disagreement - cut + P [ZMOD m] := by
    apply Int.modEq_iff_dvd.mpr
    have he : (disagreement - cut + P) - (disagreement - (cut + j * N) + P) = j * N := by ring
    rw [he]
    exact hm.mul_left j
  have hclock (c : ℤ) :
      φ (adjusted - (cut + j * N) + P + c - L) = φ (adjusted - cut + P + c - L) := by
    rw [show adjusted - (cut + j*N) + P + c - L = adjusted - cut + P + c - L - j * N by ring,
      map_sub, show j * N = j • N from rfl, map_zsmul, hperiod, zsmul_zero, sub_zero]
  simp only [Retained, (CloseMod.congr (hdd N dvd_rfl)), (CloseMod.congr (hdd ell hdiv)), hclock]

/-- The maximal usable block count leaves a residual interval of length one block. -/
theorem maximal_block_count {N G cut disagreement : ℤ} (hN : 0 < N)
    (hfit : G ≤ disagreement - cut) :
    ∃ j : ℕ, G ≤ disagreement - (cut + (j : ℤ) * N) ∧
      disagreement - (cut + (j : ℤ) * N) < G + N ∧
      ∀ k : ℕ, G ≤ disagreement - (cut + (k : ℤ) * N) → k ≤ j := by
  let d := disagreement - cut - G
  have hd : 0 ≤ d := by dsimp [d]; omega
  let j := (d / N).toNat
  have hj : (j : ℤ) = d / N := Int.toNat_of_nonneg (Int.ediv_nonneg hd hN.le)
  have hmod := Int.emod_add_mul_ediv d N
  have hmod₀ := Int.emod_nonneg d hN.ne'
  have hmod₁ := Int.emod_lt_of_pos d hN
  have he : disagreement - (cut + (j : ℤ) * N) = G + d % N := by
    rw [hj, mul_comm]
    dsimp only [d] at hmod ⊢
    omega
  refine ⟨j, by omega, by omega, ?_⟩
  intro k hk
  have hh : (k : ℤ) ≤ d / N := (Int.le_ediv_iff_mul_le hN).mpr (by dsimp [d]; omega)
  rw [← hj] at hh
  exact_mod_cast hh

end EpisodeDeep
end StarHeight
