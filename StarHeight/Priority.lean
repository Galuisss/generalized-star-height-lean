module

public import StarHeight.Bounds
public import StarHeight.EpisodeOffsets

/-! Separating the distinguished residue in a sparse set by testing at most
one bit per competitor. Only equal-offset comparisons use the score. -/

@[expose] public section
open scoped Classical

namespace StarHeight.EpisodeCompetition

variable {K r : ℕ}
abbrev Priority (K r : ℕ) := Fin K → Option (Fin r × Bool)

def bit (r : ℕ) (x : ℤ) (i : Fin r) : Bool := (x % (2^r : ℤ)).toNat.testBit i

def score (π : Priority K r) (x : ℤ) : ℕ :=
  if ∀ j i b, π j = some (i,b) → bit r x i = b then 0 else 1

theorem different_bit {x y : ℤ} (hne : x % (2^r : ℤ) ≠ y % (2^r : ℤ)) :
    ∃ i, bit r x i ≠ bit r y i := by
  by_contra! h
  have hx := Int.emod_nonneg x (show (2:ℤ)^r ≠ 0 by positivity)
  have hy := Int.emod_nonneg y (show (2:ℤ)^r ≠ 0 by positivity)
  have he : (x % (2^r : ℤ)).toNat = (y % (2^r : ℤ)).toNat := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < r
    · exact h ⟨i,hi⟩
    have lt (z : ℤ) : (z % (2^r : ℤ)).toNat < 2^i := by
      have hb := Int.emod_lt_of_pos z (show 0 < (2:ℤ)^r by positivity)
      have hn : ((2^r : ℕ) : ℤ) = (2:ℤ)^r := by push_cast;rfl
      exact lt_of_lt_of_le (show (z % (2^r : ℤ)).toNat < 2^r by omega)
        (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi))
    rw [Nat.testBit_lt_two_pow (lt x),Nat.testBit_lt_two_pow (lt y)]
  omega

theorem priority_exists (D : Finset ℤ) (hd : D.card ≤ K) (x : ℤ)
    (hne : ∀ δ ∈ D, (x - δ) % (2^r : ℤ) ≠ x % (2^r : ℤ)) :
    ∃ π : Priority K r, ∀ δ ∈ D, score π x < score π (x - δ) := by
  choose i hi using fun t : D => different_bit (hne t t.property)
  let e : D ↪ Fin K := (Fintype.equivFin D).toEmbedding.trans
    (Fin.castLEEmb (show Fintype.card D ≤ K by simpa))
  let π (j : Fin K) : Option (Fin r × Bool) :=
    if h : ∃ t, e t = j then some (i h.choose,bit r x (i h.choose)) else none
  have hs : score π x = 0 := by
    apply ite_eq_left
    intro j a b h
    unfold π at h
    split at h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rfl
    · contradiction
  refine ⟨π,fun δ hδ => ?_⟩
  rw [hs,score,ite_eq_right]
  · exact Nat.one_pos
  · intro h
    let t : D := ⟨δ,hδ⟩
    have hj : ∃ u, e u = e t := ⟨_,rfl⟩
    exact hi t (h (e t) (i t) (bit r x (i t)) (by
      rw [show π (e t) = _ from dite_eq_left hj,e.injective hj.choose_spec]))

theorem priority_bound (c K : ℕ) :
    ∀ᶠ r : ℕ in Filter.atTop, 1000 * (c * (2*r+1)^K * (25 * (c*(2*r+1)^K+1)^8 + 1) + 1) < 2^r := by
  open PolynomialBound in
  have h := (const c).mul ((((const 2).mul linear).add (const 1)).pow K)
  exact ((PolynomialBound.const 1000).mul
    ((h.mul (((PolynomialBound.const 25).mul ((h.add (PolynomialBound.const 1)).pow 8)).add
      (PolynomialBound.const 1))).add (PolynomialBound.const 1))).eventually_lt

/-- Allocate a distinct compact slot for every specification and priority.
The modulus is fixed before any group of slots is translated. -/
structure Compact (E : Type*) [Fintype E] (K r : ℕ) where
  base : E × Priority K r → ℤ
  inj : Function.Injective base
  h₀ : ℤ
  hp : 0 < h₀
  modulus : 100*h₀ < (2:ℤ)^r
  pos : ∀ i, 0 < base i
  bound : ∀ i, base i < h₀
  unique : FourSumUnique (Set.range base).toFinset

theorem compact_exists (E : Type*) [Fintype E] (K : ℕ) :
    ∃ r : ℕ, Nonempty (Compact E K r) := by
  classical
  obtain ⟨r,hr⟩ := (priority_bound (Fintype.card E) K).exists
  let n := Fintype.card (E × Priority K r)
  have hn : n = Fintype.card E * (2*r+1)^K := by
    simp [n,Priority,mul_comm r 2]
  obtain ⟨P,hP,huniq,hpos⟩ := exists_four_sum_offsets n
  let e := Fintype.equivOfCardEq (α := E × Priority K r) (β := ↥P) (by simpa [n] using hP.symm)
  let f (i : E × Priority K r) := (e i).val
  have hpf : (Set.range f).toFinset = P := by
    ext p
    rw [Set.mem_toFinset]
    exact ⟨fun ⟨i,he⟩ => he ▸ (e i).property, fun h => ⟨e.symm ⟨p,h⟩,by simp [f]⟩⟩
  let a := (n : ℤ) * (25 * ((n:ℤ)+1)^8 + 1) + 1
  have hb : 1000 * a < (2:ℤ)^r := by
    rw [← hn] at hr
    unfold a
    exact_mod_cast hr
  have ha : 0 < a := by unfold a; positivity
  exact ⟨r,⟨f,Subtype.val_injective.comp e.injective,a,ha,by omega,
    fun i => (hpos _ (e i).property).1,
    fun i => by have := (hpos _ (e i).property).2;unfold f a;omega,by rwa [hpf]⟩⟩

end StarHeight.EpisodeCompetition
