module

public import StarHeight.Counts
public import Mathlib.Data.List.PeriodicityLemma
public import Mathlib.Data.List.Rotate
public import OAI.Computability.StarHeight.PeriodicLanguages

/-! Star-free descriptions of periodic words with a primitive period. -/

@[expose] public section

open scoped Computability
open List OAI.GeneralizedStarHeight.PeriodicTemplates

namespace StarHeight

variable {α : Type*}

/-- A finite word is primitive if none of its nontrivial cyclic shifts fixes it. -/
def IsPrimitiveWord (u : List α) : Prop :=
  u ≠ [] ∧ ∀ k, 0 < k → k < u.length → u.rotate k ≠ u

private def lengthLanguage (n : ℕ) : Language α := {w | w.length = n}

private theorem atMost_lengthLanguage (n : ℕ) :
    AtMost 0 (lengthLanguage n : Language α) := by
  have lenOne : lengthLanguage 1 = (1 : Language α)ᶜ ⊓
      ((1 : Language α)ᶜ * (1 : Language α)ᶜ)ᶜ := by
    ext w
    change w.length = 1 ↔ w ≠ [] ∧ w ∉ (1 : Language α)ᶜ * (1 : Language α)ᶜ
    rw [Language.mem_mul]
    constructor
    · intro h
      refine ⟨fun e => by simp [e] at h, ?_⟩
      rintro ⟨u, hu, v, hv, rfl⟩
      change u ≠ [] at hu
      change v ≠ [] at hv
      have := List.length_pos_of_ne_nil hu
      have := List.length_pos_of_ne_nil hv
      rw [List.length_append] at h
      omega
    · rintro ⟨hne, h⟩
      cases w with
      | nil => exact (hne rfl).elim
      | cons a l =>
        cases l with
        | nil => rfl
        | cons b l => exact False.elim (h ⟨[a], by change [a] ≠ []; simp, b :: l, by change b :: l ≠ []; simp, rfl⟩)
  have lenSucc (n : ℕ) :
      (lengthLanguage (n + 1) : Language α) = lengthLanguage 1 * lengthLanguage n := by
    ext w
    rw [Language.mem_mul]
    change w.length = n + 1 ↔ ∃ u, u.length = 1 ∧ ∃ v, v.length = n ∧ u ++ v = w
    constructor
    · intro h
      cases w with
      | nil => simp at h
      | cons x v => exact ⟨[x], rfl, v, by simpa using h, rfl⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      simp [hu, hv, Nat.add_comm]
  have hOne : AtMost 0 (lengthLanguage 1 : Language α) := by
    rw [lenOne]
    exact AtMost.one.compl.inf (AtMost.one.compl.mul AtMost.one.compl).compl
  induction n with
  | zero =>
    convert (AtMost.one : AtMost 0 (1 : Language α)) using 1
    ext w
    change w.length = 0 ↔ w = []
    exact List.length_eq_zero_iff
  | succ n ih =>
    rw [lenSucc]
    exact hOne.mul ih

theorem length_wordPower (u : List α) (k : ℕ) :
    (wordPower u k).length = k * u.length := by
  induction k with
  | zero => simp
  | succ k ih => simp [wordPower_add, ih, Nat.succ_mul]

theorem wordPower_period (u : List α) (k : ℕ) :
    List.HasPeriod (wordPower u k) u.length := by
  cases k with
  | zero => simp
  | succ k =>
    have eq : (wordPower u (k + 1)).take u.length = u := by
      rw [Nat.add_comm, wordPower_add, wordPower_one, List.take_append_of_le_length (by rfl)]
      simp
    rw [List.HasPeriod, eq]
    refine ⟨u, ?_⟩
    calc
      wordPower u (k + 1) ++ u = wordPower u ((k + 1) + 1) := by
        simp only [wordPower_add, wordPower_one, List.append_assoc]
      _ = u ++ wordPower u (k + 1) := by
        rw [Nat.add_comm (k + 1) 1, wordPower_add, wordPower_one]

private theorem prefix_getElem?_eq {u w : List α} (hp : u <+: w) {i : ℕ}
    (hi : i < u.length) : w[i]? = u[i]? := by
  rw [List.getElem?_eq_getElem hi]
  exact List.prefix_iff_getElem?.mp hp i hi

theorem period_wordPower_eq {u w : List α} (hu : u ≠ []) (hp : u <+: w)
    (hper : List.HasPeriod w u.length) (hdvd : u.length ∣ w.length) :
    w = wordPower u (w.length / u.length) := by
  have hlv : (wordPower u (w.length / u.length)).length = w.length := by
    rw [length_wordPower, Nat.div_mul_cancel hdvd]
  have hv : u <+: wordPower u (w.length / u.length) := by
    have hz : 0 < w.length / u.length := Nat.div_pos hp.length_le (List.length_pos_of_ne_nil hu)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hz)
    rw [hk, Nat.succ_eq_add_one, Nat.add_comm, wordPower_add, wordPower_one]
    exact List.prefix_append _ _
  apply List.ext_getElem? fun i => ?_
  by_cases hi : i < w.length
  · have hj := Nat.mod_lt i (List.length_pos_of_ne_nil hu)
    have hvi : i < (wordPower u (w.length / u.length)).length := by rwa [hlv]
    rw [← hper.getElem?_mod _ i _ hi,
      ← (wordPower_period u (w.length / u.length)).getElem?_mod _ i _ hvi,
      prefix_getElem?_eq hp hj, prefix_getElem?_eq hv hj]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private theorem period_suffix_rotate {u w : List α} (hu : u ≠ []) (hp : u <+: w)
    (hper : List.HasPeriod w u.length) (i : ℕ) (hi : i + u.length ≤ w.length) :
    (w.drop i).take u.length = u.rotate i := by
  have hl : ((w.drop i).take u.length).length = u.length := by
    rw [List.length_take, List.length_drop, min_eq_left (by omega)]
  apply List.ext_getElem? fun j => ?_
  by_cases hj : j < u.length
  · rw [List.getElem?_take_of_lt hj, List.getElem?_drop,
      ← hper.getElem?_mod _ (i + j) _ (by omega), prefix_getElem?_eq hp (Nat.mod_lt _ (List.length_pos_of_ne_nil hu)),
      List.getElem?_rotate hj, Nat.add_comm]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hj)]

private theorem dvd_length_of_period_anchors {u w : List α} (hu : IsPrimitiveWord u)
    (hp : u <+: w) (hs : u <:+ w) (hper : List.HasPeriod w u.length) :
    u.length ∣ w.length := by
  obtain ⟨p, rfl⟩ := hs
  have hrot : u.rotate p.length = u := by
    simpa [List.drop_left, List.take_length] using
      (period_suffix_rotate hu.1 hp hper p.length (by simp)).symm
  have hzero : p.length % u.length = 0 := by
    by_contra hn
    exact hu.2 _ (Nat.pos_of_ne_zero hn) (Nat.mod_lt _ (List.length_pos_of_ne_nil hu.1))
      ((List.rotate_mod _ _).trans hrot)
  simp only [List.length_append, Nat.dvd_add_self_right]
  exact Nat.dvd_of_mod_eq_zero hzero

private def unequalWindow (u : List α) : Language α :=
  lengthLanguage (u.length + 1) ⊓
    (⨆ a : {a // a ∈ u}, ({[a.val]} : Language α) * lengthLanguage (u.length - 1) *
      {[a.val]})ᶜ

private theorem atMost_unequalWindow (u : List α) : AtMost 0 (unequalWindow u) := by
  classical
  have : Finite {a // a ∈ u} := (List.finite_toSet u).to_subtype
  apply (atMost_lengthLanguage _).inf
  exact (AtMost.iSup fun a : {a // a ∈ u} =>
    ((AtMost.letter a.val).mul (atMost_lengthLanguage _)).mul (AtMost.letter a.val)).compl

private theorem hasPeriod_of_avoidUnequal {u w : List α} (hu : u ≠ [])
    (h : ¬ ∃ v, v <:+: w ∧ v ∈ unequalWindow u) :
    List.HasPeriod w u.length := by
  rw [List.hasPeriod_iff_getElem?]
  intro i hi
  have hlen : ((w.drop i).take (u.length + 1)).length = u.length + 1 := by
    rw [List.length_take, List.length_drop, min_eq_left (by omega)]
  let b := (w.drop i).take (u.length + 1)
  have hb : b <:+: w :=
    ⟨w.take i, (w.drop i).drop (u.length + 1), by simp [b, List.append_assoc]⟩
  have hm : b ∈ (⨆ a : {a // a ∈ u},
      ({[a.val]} : Language α) * lengthLanguage (u.length - 1) * {[a.val]}) := by
    by_contra hm
    exact h ⟨b, hb, hlen, hm⟩
  obtain ⟨a, ha⟩ := Language.mem_iSup.mp hm
  obtain ⟨l, hl, r, hr, he⟩ := Language.mem_mul.mp ha
  obtain ⟨l', h'l, t, ht, rfl⟩ := Language.mem_mul.mp hl
  obtain rfl : l' = [a.val] := h'l
  obtain rfl : r = [a.val] := hr
  change t.length = u.length - 1 at ht
  have hu' := List.length_pos_of_ne_nil hu
  have h0 : b[0]? = w[i]? := by simp [b]
  have hn : b[u.length]? = w[i + u.length]? := by
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  rw [← h0, ← hn, ← he]
  have he' : u.length = ([a.val] ++ t).length := by simp; omega
  rw [List.getElem?_append_right (i := u.length) (by omega), ← he', Nat.sub_self]
  rfl

private theorem avoidUnequal_of_period {u w : List α} (hu : u ≠ [])
    (hp : u <+: w) (hper : List.HasPeriod w u.length) :
    ¬ ∃ v, v <:+: w ∧ v ∈ unequalWindow u := by
  rintro ⟨v, ⟨s, t, rfl⟩, hv⟩
  change v.length = u.length + 1 ∧ _ at hv
  have hperiodV := hper.factor (u := s) (v := v) (w := t)
  have he := List.hasPeriod_iff_getElem?.mp hperiodV 0 (by omega)
  have hindex : s.length < (s ++ v ++ t).length := by simp; omega
  have hx := hper.getElem?_mod _ s.length _ hindex
  rw [prefix_getElem?_eq hp (Nat.mod_lt _ (List.length_pos_of_ne_nil hu))] at hx
  let a := u[s.length % u.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hu))
  have hfirst : v[0]? = some a := by
    rw [List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_of_ne_nil hu)),
      List.append_assoc, List.getElem?_append_right (by rfl), Nat.sub_self,
      List.getElem?_append_left (by omega)] at hx
    exact hx.symm
  have hlast : v[u.length]? = some a := by simpa using he.symm.trans hfirst
  have hamem : a ∈ u := List.getElem_mem _
  apply hv.2
  apply Language.mem_iSup.mpr
  refine ⟨⟨a, hamem⟩, ?_⟩
  cases v with
  | nil => simp at hv
  | cons b v =>
    have e : b = a := by simpa using hfirst
    subst b
    let mid := v.take (u.length - 1)
    have hm : mid.length = u.length - 1 := by
      change (v.take _).length = _
      rw [List.length_take, min_eq_left]
      have := hv.1
      simp only [List.length_cons] at this
      omega
    have he' : v = mid ++ [a] := by
      apply List.ext_getElem? fun j => ?_
      have hlen : v.length = u.length := by simpa using hv.1
      by_cases hj : j < u.length - 1
      · rw [List.getElem?_append_left (by simpa [hm]), List.getElem?_take_of_lt hj]
      · have hn : u.length - 1 + 1 = u.length := by
          have := List.length_pos_of_ne_nil hu
          omega
        by_cases hj' : j < v.length
        · have e : j = u.length - 1 := by omega
          rw [e, List.getElem?_append_right (by simp [hm]), hm, Nat.sub_self]
          rw [← hn, List.getElem?_cons_succ] at hlast
          exact hlast
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    exact ⟨[a] ++ mid, Language.append_mem_mul rfl hm, [a], rfl, by simp [he']⟩

/-- A single primitive period has a star-free Kleene closure. -/
theorem atMost_zero_singleton_star_of_primitive (u : List α) (hu : IsPrimitiveWord u) :
    AtMost 0 (({u} : Language α)∗) := by
  let T : Language α := (0 : Language α)ᶜ
  let L := (({u} : Language α) * T) ⊓ (T * ({u} : Language α)) ⊓
    (T * unequalWindow u * T)ᶜ
  have hT : AtMost 0 T := AtMost.zero.compl
  have hU : AtMost 0 ({u} : Language α) := AtMost.singleton u
  have hL : AtMost 0 L :=
    ((hU.mul hT).inf (hT.mul hU)).inf (hT.mul (atMost_unequalWindow u) |>.mul hT).compl
  have hl (w : List α) : w ∈ L ↔ u <+: w ∧ u <:+ w ∧
      (¬ ∃ v, v <:+: w ∧ v ∈ unequalWindow u) := by
    change (w ∈ ({u} : Language α) * T ∧ w ∈ T * ({u} : Language α)) ∧
      w ∉ T * unequalWindow u * T ↔ _
    have hwin : w ∈ T * unequalWindow u * T ↔ ∃ v, v <:+: w ∧ v ∈ unequalWindow u := by
      simp only [Language.mem_mul]
      constructor
      · rintro ⟨_, ⟨x, _, v, hv, rfl⟩, y, _, rfl⟩
        exact ⟨v, ⟨x, y, rfl⟩, hv⟩
      · rintro ⟨v, ⟨x, y, rfl⟩, hv⟩
        exact ⟨x ++ v, ⟨x, fun h => h, v, hv, rfl⟩, y, fun h => h, rfl⟩
    rw [hwin]
    simp only [Language.mem_mul]
    have ht (x : List α) : x ∈ T ↔ True := ⟨fun _ => trivial, fun _ h => h⟩
    simp only [ht, true_and, List.IsPrefix, List.IsSuffix, and_assoc]
    change ((∃ a, a = u ∧ ∃ b, a ++ b = w) ∧
      (∃ a b, b = u ∧ a ++ b = w) ∧ _) ↔ _
    constructor
    · rintro ⟨⟨_, rfl, b, hb⟩, ⟨a, _, rfl, ha⟩, h⟩
      exact ⟨⟨b, hb⟩, ⟨a, ha⟩, h⟩
    · rintro ⟨⟨b, hb⟩, ⟨a, ha⟩, h⟩
      exact ⟨⟨u, rfl, b, hb⟩, ⟨a, u, rfl, ha⟩, h⟩
  suffices e : (({u} : Language α)∗) = 1 + L by rw [e]; exact AtMost.one.add hL
  ext w
  rw [singleton_star, Language.mem_add, hl]
  change (∃ i, w = wordPower u i) ↔ w = [] ∨ _
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | zero => exact Or.inl rfl
    | succ i =>
      refine Or.inr ⟨?_, ?_, ?_⟩
      · rw [Nat.add_comm, wordPower_add, wordPower_one]
        exact List.prefix_append _ _
      · rw [wordPower_add, wordPower_one]
        exact ⟨_, rfl⟩
      · apply avoidUnequal_of_period hu.1 _ (wordPower_period u _)
        rw [Nat.add_comm, wordPower_add, wordPower_one]
        exact List.prefix_append _ _
  · rintro (rfl | ⟨hp, hs, hav⟩)
    · exact ⟨0, rfl⟩
    · have hper := hasPeriod_of_avoidUnequal hu.1 hav
      exact ⟨_, period_wordPower_eq hu.1 hp hper (dvd_length_of_period_anchors hu hp hs hper)⟩

end StarHeight
