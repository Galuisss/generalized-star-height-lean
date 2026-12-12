module

public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Data.ZMod.QuotientRing

@[expose] public section

namespace StarHeight.Powers
open scoped Pointwise

private def bitA (l : ℕ) : Bool → Bool → List ℕ
  | false, true => [0, 2]
  | true, true => [l, l + 2]
  | false, false => [l + 1]
  | true, false => [1]

private def bitB (l : ℕ) : Bool → Bool → ℕ × ℕ
  | false, true => (0, l - 4)
  | true, true => (l, 2 * l - 4)
  | false, false => (2 * l - 3, 2 * l - 3)
  | true, false => (2 * l - 2, 2 * l - 2)

private def bitK (l : ℕ) : Bool → Bool → ℕ → Prop
  | false, true, j => j < l
  | true, true, j => l ≤ j
  | false, false, j => j = 0 ∨ j = l - 1 ∨ l + 1 ≤ j ∧ j ≤ 2 * l - 3
  | true, false, j => 1 ≤ j ∧ j ≤ l - 2 ∨ j = l ∨ j = 2 * l - 2

private def intervalSum (n j a lo hi : ℕ) : Prop :=
  a + lo ≤ j ∧ j ≤ a + hi ∨ a + lo ≤ j + n ∧ j + n ≤ a + hi

private theorem intervalSum_iff {n j a lo hi : ℕ} :
    intervalSum n j a lo hi ↔
      ∃ b, lo ≤ b ∧ b ≤ hi ∧ (a + b = j ∨ a + b = j + n) := by
  constructor
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact ⟨j - a, by omega, by omega, .inl (by omega)⟩
    · exact ⟨j + n - a, by omega, by omega, .inr (by omega)⟩
  · rintro ⟨b, h₁, h₂, h | h⟩
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩

private def bitSum (l j : ℕ) (x y z₁ z₂ : Bool) : Prop :=
  ∃ a ∈ bitA l x z₁, intervalSum (2 * l - 1) j a (bitB l y z₂).1 (bitB l y z₂).2

private theorem bitTable {l j : ℕ} (hl : 6 ≤ l) (hj : j < 2 * l - 1)
    (x y z : Bool) :
    (if z then bitSum l j x y true true ∨ bitSum l j x y false false
          else bitSum l j x y true false ∨ bitSum l j x y false true ∨
            bitSum l j x y false false) ↔ bitK l (x ^^ y) z j := by
  cases x <;> cases y <;> cases z <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor, Bool.true_xor, Bool.not_true,
      Bool.not_false, bitSum, bitA, bitB, bitK, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, intervalSum] <;> omega

private noncomputable def oneA (l d : ℕ) (x : Bool) :
    Set (ZMod d × ZMod (2 * l - 1)) :=
  { a | a.2.val ∈ bitA l x (decide (a.1 = 0)) }

private noncomputable def oneB (l d : ℕ) (y : Bool) :
    Set (ZMod d × ZMod (2 * l - 1)) :=
  { b | let bounds := bitB l y (decide (b.1 = 0))
        bounds.1 ≤ b.2.val ∧ b.2.val ≤ bounds.2 }

private noncomputable def oneGamma (l d : ℕ) (j : ZMod d × ZMod (2 * l - 1)) : Bool :=
  if j.1 = 0 then decide (l ≤ j.2.val)
  else decide (1 ≤ j.2.val ∧ j.2.val ≤ l - 2 ∨ j.2.val = l ∨ j.2.val = 2 * l - 2)

private theorem gamma_iff {l d : ℕ} (hl : 6 ≤ l)
    (j : ZMod d × ZMod (2 * l - 1)) (t : Bool) :
    bitK l t (decide (j.1 = 0)) j.2.val ↔ oneGamma l d j = t := by
  have : NeZero (2 * l - 1) := ⟨by omega⟩
  have hj := j.2.val_lt
  cases t <;> by_cases h : j.1 = 0 <;>
    simp [oneGamma, bitK, h, -ZMod.val_eq_zero]
  omega

private theorem exists_first_split {d : ℕ} (hd : 3 ≤ d) (r : ZMod d)
    {z₁ z₂ : Bool}
    (h : if r = 0 then (z₁ = true ∧ z₂ = true) ∨ (z₁ = false ∧ z₂ = false)
                     else (z₁ = true ∧ z₂ = false) ∨ (z₁ = false ∧ z₂ = true) ∨
                       (z₁ = false ∧ z₂ = false)) :
    ∃ a b : ZMod d, decide (a = 0) = z₁ ∧ decide (b = 0) = z₂ ∧ a + b = r := by
  have h1 : (1 : ZMod d) ≠ 0 := by
    have hv : (1 : ZMod d).val = 1 := by
      simpa using ZMod.val_natCast_of_lt (n := d) (a := 1) (by omega)
    intro he
    rw [he, ZMod.val_zero] at hv
    omega
  have h2 : (2 : ZMod d) ≠ 0 := by
    have hv : (2 : ZMod d).val = 2 := by
      simpa using ZMod.val_natCast_of_lt (n := d) (a := 2) (by omega)
    intro he
    rw [he, ZMod.val_zero] at hv
    omega
  have h12 : (1 : ZMod d) ≠ 2 := by
    have hv1 : (1 : ZMod d).val = 1 := by
      simpa using ZMod.val_natCast_of_lt (n := d) (a := 1) (by omega)
    have hv2 : (2 : ZMod d).val = 2 := by
      simpa using ZMod.val_natCast_of_lt (n := d) (a := 2) (by omega)
    intro he
    rw [he] at hv1
    omega
  by_cases hr : r = 0
  · simp only [hr] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, 0, by simp, by simp, by simp [hr]⟩
    · exact ⟨1, -1, by simp [h1], by simpa using h1, by simp [hr]⟩
  · simp only [hr, ite_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, r, by simp, by simp [hr], by simp⟩
    · exact ⟨r, 0, by simp [hr], by simp, by simp⟩
    · by_cases h : r = 1
      · exact ⟨2, r - 2, by simp [h2], by simp [h, sub_eq_zero, h12], by abel⟩
      · exact ⟨1, r - 1, by simp [h1], by simp [sub_eq_zero, h], by abel⟩

private theorem first_split_cases {d : ℕ} (a b : ZMod d) :
    let z₁ := decide (a = 0)
    let z₂ := decide (b = 0)
    if a + b = 0 then (z₁ = true ∧ z₂ = true) ∨ (z₁ = false ∧ z₂ = false)
    else (z₁ = true ∧ z₂ = false) ∨ (z₁ = false ∧ z₂ = true) ∨
      (z₁ = false ∧ z₂ = false) := by
  by_cases h₁ : a = 0 <;> by_cases h₂ : b = 0 <;> simp [h₁, h₂]

private theorem one_sum {d l : ℕ} (hd : 3 ≤ d) (hl : 6 ≤ l)
    (x y : Bool) (j : ZMod d × ZMod (2 * l - 1)) :
    j ∈ oneA l d x + oneB l d y ↔ y = (x ^^ oneGamma l d j) := by
  have : NeZero (2 * l - 1) := ⟨by omega⟩
  have hj := j.2.val_lt
  have split_second (z₁ z₂ : Bool) : bitSum l j.2.val x y z₁ z₂ ↔
      ∃ a b : ZMod (2 * l - 1),
        a.val ∈ bitA l x z₁ ∧ (bitB l y z₂).1 ≤ b.val ∧
          b.val ≤ (bitB l y z₂).2 ∧ a + b = j.2 := by
    constructor
    · rintro ⟨a, ha, hi⟩
      obtain ⟨b, hb₁, hb₂, hab⟩ := intervalSum_iff.mp hi
      have ha' : a < 2 * l - 1 := by
        cases x <;> cases z₁ <;>
          simp only [bitA, List.mem_cons, List.not_mem_nil, or_false] at ha <;> omega
      have hb' : b < 2 * l - 1 := by cases y <;> cases z₂ <;> simp [bitB] at hb₂ <;> omega
      refine ⟨(a : ZMod (2 * l - 1)), (b : ZMod (2 * l - 1)), ?_⟩
      rw [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb', ← Nat.cast_add]
      refine ⟨ha, hb₁, hb₂, ?_⟩
      rcases hab with h | h <;> simp [h]
    · rintro ⟨a, b, ha, hb₁, hb₂, hab⟩
      refine ⟨a.val, ha, intervalSum_iff.mpr ⟨b.val, hb₁, hb₂, ?_⟩⟩
      by_cases h : a.val + b.val < 2 * l - 1
      · exact .inl ((ZMod.val_add_of_lt h).symm.trans (congrArg ZMod.val hab))
      · right
        rw [← hab]
        exact ZMod.val_add_val_of_le (by omega)
  have sum_iff : j ∈ oneA l d x + oneB l d y ↔
      (if j.1 = 0 then bitSum l j.2.val x y true true ∨ bitSum l j.2.val x y false false
       else bitSum l j.2.val x y true false ∨ bitSum l j.2.val x y false true ∨
            bitSum l j.2.val x y false false) := by
    constructor
    · rintro ⟨a, ha, b, hb, hab⟩
      have h₁ := congrArg Prod.fst hab
      have h₂ := congrArg Prod.snd hab
      change a.1 + b.1 = j.1 at h₁
      change a.2 + b.2 = j.2 at h₂
      have hs := first_split_cases a.1 b.1
      dsimp only at hs
      rw [h₁] at hs
      have ht := (split_second (decide (a.1 = 0)) (decide (b.1 = 0))).mpr
        ⟨a.2, b.2, ha, hb.1, hb.2, h₂⟩
      split at hs <;> rename_i h <;> simp only [h, ite_true, ite_false]
      · rcases hs with ⟨hₐ, hᵦ⟩ | ⟨hₐ, hᵦ⟩ <;> rw [hₐ, hᵦ] at ht
        · exact .inl ht
        · exact .inr ht
      · rcases hs with ⟨hₐ, hᵦ⟩ | ⟨hₐ, hᵦ⟩ | ⟨hₐ, hᵦ⟩ <;> rw [hₐ, hᵦ] at ht
        · exact .inl ht
        · exact .inr (.inl ht)
        · exact .inr (.inr ht)
    · intro h
      have lift {z₁ z₂ : Bool} (h₁ : if j.1 = 0 then (z₁ = true ∧ z₂ = true) ∨
          (z₁ = false ∧ z₂ = false) else (z₁ = true ∧ z₂ = false) ∨
          (z₁ = false ∧ z₂ = true) ∨ (z₁ = false ∧ z₂ = false))
          (h₂ : bitSum l j.2.val x y z₁ z₂) :
          j ∈ oneA l d x + oneB l d y := by
        obtain ⟨a₁, b₁, ha₁, hb₁, hab₁⟩ := exists_first_split hd j.1 h₁
        obtain ⟨a₂, b₂, ha₂, hb₂, hb₂', hab₂⟩ := (split_second z₁ z₂).mp h₂
        refine ⟨(a₁, a₂), ?_, (b₁, b₂), ?_, Prod.ext hab₁ hab₂⟩
        · change a₂.val ∈ bitA l x (decide (a₁ = 0))
          rwa [ha₁]
        · change (bitB l y (decide (b₁ = 0))).1 ≤ b₂.val ∧
            b₂.val ≤ (bitB l y (decide (b₁ = 0))).2
          simpa only [hb₁] using And.intro hb₂ hb₂'
      split at h <;> rename_i hj₁
      · rcases h with h | h <;> exact lift (by simp [hj₁]) h
      · rcases h with h | h | h <;> exact lift (by simp [hj₁]) h
  rw [sum_iff]
  have htable := bitTable hl hj x y (decide (j.1 = 0))
  have hg := gamma_iff hl j (x ^^ y)
  have hxor : oneGamma l d j = (x ^^ y) ↔ y = (x ^^ oneGamma l d j) := by
    cases x <;> cases y <;> cases oneGamma l d j <;> decide
  rw [← hxor, ← hg]
  by_cases hx : j.1 = 0 <;> simpa [hx] using htable

private theorem oneA_zero (l d : ℕ) : 0 ∈ oneA l d false := by
  change (0 : ZMod (2 * l - 1)).val ∈ bitA l false (decide ((0 : ZMod d) = 0))
  simp [bitA]

private theorem oneB_zero (l d : ℕ) : 0 ∈ oneB l d false := by
  change (bitB l false (decide ((0 : ZMod d) = 0))).1 ≤
      (0 : ZMod (2 * l - 1)).val ∧ (0 : ZMod (2 * l - 1)).val ≤
        (bitB l false (decide ((0 : ZMod d) = 0))).2
  simp [bitB]


/-- Cyclic sumsets that read a translation on a finite binary coordinate space. -/
structure BinarySumScheme (ι : Type*) (m : ℕ) where
  left : (ι → Bool) → Set (ZMod m)
  right : (ι → Bool) → Set (ZMod m)
  shift : ZMod m → ι → Bool
  sum_iff (x y : ι → Bool) (j : ZMod m) :
    j ∈ left x + right y ↔ y = fun i => x i ^^ shift j i
  zero_left : 0 ∈ left (fun _ => false)
  zero_right : 0 ∈ right (fun _ => false)

private theorem sumScheme_of_coprime {ι : Type*} [Fintype ι]
    (d l : ι → ℕ) (hd : ∀ i, 3 ≤ d i) (hl : ∀ i, 6 ≤ l i)
    (hc : ∀ i, (d i).Coprime (2 * l i - 1))
    (hp : Pairwise (fun i j => (d i * (2 * l i - 1)).Coprime (d j * (2 * l j - 1)))) :
    Nonempty (BinarySumScheme ι (∏ i, d i * (2 * l i - 1))) := by
  classical
  let e := ZMod.prodEquivPi (fun i => d i * (2 * l i - 1)) hp
  let coord (a : ZMod (∏ i, d i * (2 * l i - 1))) (i : ι) :=
    ZMod.chineseRemainder (hc i) (e a i)
  have coord_add (a b) (i : ι) : coord (a + b) i = coord a i + coord b i := by
    simp [coord, Pi.add_apply]
  have coord_zero (i : ι) : coord 0 i = 0 := by simp [coord]
  have coord_injective : ∀ {a b}, (∀ i, coord a i = coord b i) → a = b := by
    intro a b hab
    apply e.injective
    funext i
    exact (ZMod.chineseRemainder (hc i)).injective (hab i)
  have coord_surjective : ∀ a : ∀ i, ZMod (d i) × ZMod (2 * l i - 1),
      ∃ b, ∀ i, coord b i = a i := by
    intro a
    refine ⟨e.symm (fun i => (ZMod.chineseRemainder (hc i)).symm (a i)), ?_⟩
    intro i
    simp [coord]
  refine ⟨{
    left := fun x => { a | ∀ i, coord a i ∈ oneA (l i) (d i) (x i) }
    right := fun y => { b | ∀ i, coord b i ∈ oneB (l i) (d i) (y i) }
    shift := fun j i => oneGamma (l i) (d i) (coord j i)
    sum_iff := ?_
    zero_left := ?_
    zero_right := ?_ }⟩
  · intro x y j
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      funext i
      exact (one_sum (hd i) (hl i) (x i) (y i) (coord (a + b) i)).mp
        (by rw [coord_add]; exact Set.add_mem_add (ha i) (hb i))
    · intro h
      have exists_coords i := (one_sum (hd i) (hl i) (x i) (y i) (coord j i)).mpr
        (congrFun h i)
      simp only [Set.mem_add] at exists_coords
      choose a ha b hb hab using exists_coords
      obtain ⟨a', ha'⟩ := coord_surjective a
      obtain ⟨b', hb'⟩ := coord_surjective b
      refine ⟨a', ?_, b', ?_, coord_injective fun i => ?_⟩
      · exact fun i => (ha' i).symm ▸ ha i
      · exact fun i => (hb' i).symm ▸ hb i
      · rw [coord_add, ha', hb', hab]
  · exact fun i => (coord_zero i).symm ▸ oneA_zero (l i) (d i)
  · exact fun i => (coord_zero i).symm ▸ oneB_zero (l i) (d i)

theorem binarySumScheme_exists (ι : Type*) [Finite ι] :
    ∃ m > 0, Nonempty (BinarySumScheme ι m) := by
  classical
  let := Fintype.ofFinite ι
  let index (i : ι) : ℕ := (Fintype.equivFin ι i).val
  let p (k : ℕ) := Nat.nth Nat.Prime (k + 4)
  have prime_p (k : ℕ) : (p k).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have mono_p : StrictMono p := fun _ _ h =>
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have large_p (k : ℕ) : 11 ≤ p k := by
    simpa [p, Nat.nth_prime_four_eq_eleven] using mono_p.monotone (Nat.zero_le k)
  have coprime_p {k k' : ℕ} (h : k ≠ k') : (p k).Coprime (p k') := by
    rw [(prime_p k).coprime_iff_not_dvd, Nat.dvd_prime (prime_p k')]
    exact fun h' => h'.elim (prime_p k).ne_one (fun he => h (mono_p.injective he))
  let d i := p (2 * index i)
  let l i := (p (2 * index i + 1) + 1) / 2
  have odd_p (k : ℕ) : p k % 2 = 1 :=
    ((prime_p k).eq_two_or_odd).resolve_left (by have := large_p k; omega)
  have hl i : 6 ≤ l i := by
    have := large_p (2 * index i + 1)
    dsimp [l]
    omega
  have hrep i : 2 * l i - 1 = p (2 * index i + 1) := by
    have := odd_p (2 * index i + 1)
    dsimp [l]
    omega
  have hd i : 3 ≤ d i := (by decide : 3 ≤ 11).trans (large_p _)
  have hc i : (d i).Coprime (2 * l i - 1) := by
    rw [hrep]
    exact coprime_p (by omega)
  have hp : Pairwise (fun i j => (d i * (2 * l i - 1)).Coprime (d j * (2 * l j - 1))) := by
    intro i j hij
    rw [hrep, hrep]
    have hij' : index i ≠ index j := fun h =>
      hij ((Fintype.equivFin ι).injective (Fin.ext h))
    dsimp only [d]
    exact (coprime_p (by omega)).mul_left (coprime_p (by omega)) |>.mul_right
      ((coprime_p (by omega)).mul_left (coprime_p (by omega)))
  refine ⟨_, Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr ?_),
    sumScheme_of_coprime d l hd hl hc hp⟩
  intro i _
  exact Nat.mul_ne_zero (by have := hd i; omega) (by have := hl i; omega)

end StarHeight.Powers
