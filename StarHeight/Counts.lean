module

public import StarHeight.Basic
public import StarHeight.CountsCore
public import Mathlib.Data.ZMod.Basic

/-! Modular subsequence counts on parsed words. -/

@[expose] public section

open scoped Computability
open List

namespace StarHeight

variable {α β γ : Type*}

/-- A codeword considered as a letter of the parsing alphabet. -/
abbrev Codeword (P : Language α) := {v : List α // v ∈ P}

/-- Expand a list of codewords to a physical word. -/
def decode (P : Language α) (v : List (Codeword P)) : List α :=
  (v.map Subtype.val).flatten

@[simp] theorem decode_nil (P : Language α) : decode P [] = [] := rfl

@[simp] theorem decode_cons (P : Language α) (v : Codeword P) (l : List (Codeword P)) :
    decode P (v :: l) = v.val ++ decode P l := rfl

@[simp] theorem decode_append (P : Language α) (l r : List (Codeword P)) :
    decode P (l ++ r) = decode P l ++ decode P r := by
  simp [decode]

private theorem decode_entries_mem (P : Language α) (v : List (Codeword P)) :
    OAI.GeneralizedStarHeight.EpisodeAlgebra.AllIn P (v.map Subtype.val) := by
  simp only [OAI.GeneralizedStarHeight.EpisodeAlgebra.AllIn, List.mem_map]
  rintro _ ⟨u, _, rfl⟩
  exact u.property

theorem IsPrefixCode.decode_injective {P : Language α} (hP : IsPrefixCode P) :
    Function.Injective (decode P) := by
  intro v w he
  apply List.map_injective_iff.mpr Subtype.val_injective
  exact OAI.GeneralizedStarHeight.EpisodeAlgebra.flatten_injective hP.toOAI
    (decode_entries_mem P v) (decode_entries_mem P w) he

theorem mem_kstar_iff_decode (P : Language α) (w : List α) :
    w ∈ P∗ ↔ ∃ v : List (Codeword P), decode P v = w := by
  rw [Language.mem_kstar]
  constructor
  · rintro ⟨v, rfl, hv⟩
    refine ⟨v.pmap (fun w h => ⟨w, h⟩) hv, ?_⟩
    simp [decode, List.map_pmap]
  · rintro ⟨v, rfl⟩
    exact ⟨v.map Subtype.val, rfl, decode_entries_mem P v⟩

/-- The language of physical words with a parse whose value is `r`. -/
def parsedFiber (P : Language α) (f : List (Codeword P) → β) (r : β) : Language α :=
  {w | ∃ v : List (Codeword P), decode P v = w ∧ f v = r}

@[simp] theorem mem_parsedFiber (P : Language α) (f : List (Codeword P) → β)
    (r : β) (w : List α) :
    w ∈ parsedFiber P f r ↔ ∃ v : List (Codeword P), decode P v = w ∧ f v = r :=
  Iff.rfl

@[simp] theorem decode_mem_parsedFiber {P : Language α} (hP : IsPrefixCode P)
    {f : List (Codeword P) → β} {r : β} {v : List (Codeword P)} :
    decode P v ∈ parsedFiber P f r ↔ f v = r := by
  rw [mem_parsedFiber]
  exact ⟨fun ⟨u, e, hr⟩ => hP.decode_injective e ▸ hr, fun h => ⟨v, rfl, h⟩⟩

/-- Positions start at zero in the unique prefix-code parse. -/
def positionSubsequenceCountFiber [DecidableEq α] (P : Language α)
    (v : List (Codeword P × ℕ × ℕ)) (m r : ℕ) : Language α :=
  parsedFiber P (fun w => positionSubsequenceCount v w % m) r

/-- Subsequence count with no tests on the positions of the selected codewords. -/
def subsequenceCountFiber [DecidableEq α] (P : Language α)
    (v : List (Codeword P)) (m r : ℕ) : Language α :=
  parsedFiber P (fun w => subsequenceCount v w % m) r

theorem atMost_one_parsingDomain {P : Language α} (hfin : Set.Finite (P : Set (List α))) :
    AtMost 1 P∗ :=
  (AtMost.finite (n := 0) hfin).kstar

open scoped Classical in
theorem parsedFiber_const (P : Language α) (b r : β) :
    parsedFiber P (fun _ => b) r = if b = r then P∗ else 0 := by
  by_cases e : b = r
  · rw [ite_eq_left e]
    ext w
    simp [e, mem_kstar_iff_decode]
  · rw [ite_eq_right e]
    ext w
    change (∃ v : List (Codeword P), decode P v = w ∧ b = r) ↔ False
    simp [e]

theorem atMost_one_parsedFiber_const {P : Language α} (hfin : Set.Finite (P : Set (List α)))
    (b r : β) : AtMost 1 (parsedFiber P (fun _ => b) r) := by
  classical
  rw [parsedFiber_const]
  split
  · exact atMost_one_parsingDomain hfin
  · exact AtMost.zero

theorem atMost_one_positionSubsequenceCount_fiber_nil [DecidableEq α] {P : Language α}
    (hfin : Set.Finite (P : Set (List α))) (m r : ℕ) :
    AtMost 1 (positionSubsequenceCountFiber P [] m r) := by
  simpa [positionSubsequenceCountFiber, positionSubsequenceCount, positionSubsequenceCountFrom]
    using atMost_one_parsedFiber_const hfin (1 % m) r

theorem atMost_one_positionSubsequenceCount_fiber_mod_one [DecidableEq α] {P : Language α}
    (hfin : Set.Finite (P : Set (List α))) (v : List (Codeword P × ℕ × ℕ)) (r : ℕ) :
    AtMost 1 (positionSubsequenceCountFiber P v 1 r) := by
  simpa only [positionSubsequenceCountFiber, Nat.mod_one] using
    atMost_one_parsedFiber_const hfin 0 r

/-- A finite-valued function of finitely many count residues has fibers at the same height. -/
theorem AtMost.parsedFiber_finite_map {P : Language α} (hP : IsPrefixCode P)
    {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, Finite (A i)]
    {n : ℕ} {f : (i : ι) → List (Codeword P) → A i}
    (hD : AtMost n P∗) (hf : ∀ i a, AtMost n (parsedFiber P (f i) a))
    (g : ((i : ι) → A i) → β) (b : β) :
    AtMost n (parsedFiber P (fun w => g (fun i => f i w)) b) := by
  let fibers (v : (i : ι) → A i) := P∗ ⊓ (⨅ i, parsedFiber P (f i) (v i))
  have hFib (v : (i : ι) → A i) : AtMost n (fibers v) := by
    apply hD.inf
    simpa only [compl_iSup, compl_compl] using
      (AtMost.iSup fun i => (hf i (v i)).compl).compl
  let vals := {v : ((i : ι) → A i) // g v = b}
  have eq : parsedFiber P (fun w => g (fun i => f i w)) b = ⨆ v : vals, fibers v.val := by
    ext w
    rw [mem_parsedFiber, Language.mem_iSup]
    constructor
    · rintro ⟨u, rfl, hu⟩
      refine ⟨⟨fun i => f i u, hu⟩, (mem_kstar_iff_decode _ _).mpr ⟨u, rfl⟩, ?_⟩
      exact Set.mem_iInter.mpr (fun i => (decode_mem_parsedFiber hP).mpr rfl)
    · rintro ⟨v, hdom, hv⟩
      obtain ⟨u, rfl⟩ := (mem_kstar_iff_decode _ _).mp hdom
      have e : (fun i => f i u) = v.val :=
        funext fun i => (decode_mem_parsedFiber hP).mp (Set.mem_iInter.mp hv i)
      exact ⟨u, rfl, e ▸ v.property⟩
  rw [eq]
  exact AtMost.iSup (fun v : vals => hFib v.val)

theorem mem_pow_iff_decode (P : Language α) (w : List α) (n : ℕ) :
    w ∈ P ^ n ↔ ∃ v : List (Codeword P), decode P v = w ∧ v.length = n := by
  rw [Language.mem_pow]
  constructor
  · rintro ⟨v, rfl, rfl, hv⟩
    refine ⟨v.pmap (fun w h => ⟨w, h⟩) hv, ?_, by simp⟩
    simp [decode, List.map_pmap]
  · rintro ⟨v, rfl, rfl⟩
    exact ⟨v.map Subtype.val, rfl, by simp, by
      simp only [List.mem_map]
      rintro _ ⟨u, _, rfl⟩
      exact u.property⟩

theorem AtMost.pow {P : Language α} {n : ℕ} (hP : AtMost n P) (d : ℕ) :
    AtMost n (P ^ d) := by
  induction d with
  | zero => simpa only [pow_zero] using AtMost.one
  | succ d ih => simpa only [pow_succ] using ih.mul hP

/-- A fixed residue of the number of parsed labels is expressed using one star. -/
theorem parsedFiber_length_mod (P : Language α) {m r : ℕ} (hr : r < m) :
    parsedFiber P (fun v => v.length % m) r = (P ^ m)∗ * P ^ r := by
  ext w
  rw [Language.kstar_eq_iSup_pow, Language.iSup_mul, Language.mem_iSup, mem_parsedFiber]
  simp only [← pow_mul, ← pow_add, mem_pow_iff_decode]
  constructor
  · rintro ⟨v, rfl, hv⟩
    exact ⟨v.length / m, v, rfl, by
      rw [← hv]
      exact (Nat.mod_add_div _ _).symm.trans (Nat.add_comm _ _)⟩
  · rintro ⟨q, v, rfl, hv⟩
    refine ⟨v, rfl, ?_⟩
    rw [hv, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

theorem atMost_one_parsedFiber_length_mod {P : Language α}
    (hfin : Set.Finite (P : Set (List α))) {m : ℕ} (hm : 0 < m) (r : ℕ) :
    AtMost 1 (parsedFiber P (fun v => v.length % m) r) := by
  by_cases hr : r < m
  · rw [parsedFiber_length_mod P hr]
    have h : AtMost 0 P := AtMost.finite hfin
    exact (h.pow m).kstar.mul ((h.pow r).mono (by decide))
  · have hz : parsedFiber P (fun v => v.length % m) r = 0 := by
      ext w
      change (∃ v : List (Codeword P), decode P v = w ∧ v.length % m = r) ↔ False
      refine ⟨?_, False.elim⟩
      rintro ⟨v, _, e⟩
      exact hr (e ▸ Nat.mod_lt _ hm)
    rw [hz]
    exact AtMost.zero

end StarHeight
