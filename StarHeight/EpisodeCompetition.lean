module

public import Mathlib

@[expose] public section

namespace StarHeight
namespace EpisodeCompetition

open Finset
open scoped Classical

def FourSumUnique (P : Finset ℤ) : Prop :=
  ∀ m n : Multiset ℤ, m.card = 4 → n.card = 4 →
    (∀ a ∈ m, a ∈ P) → (∀ a ∈ n, a ∈ P) → m.sum = n.sum → m = n

theorem difference_unique {P : Finset ℤ} (hP : FourSumUnique P) {a b c d : ℤ}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) (hab : a ≠ b)
    (he : a - b = c - d) : a = c ∧ b = d := by
  let m : Multiset ℤ := {a, d}
  let n : Multiset ℤ := {c, b}
  let pad : Multiset ℤ := {a, a}
  have heq : m + pad = n + pad := by
    apply hP
    · simp [m, pad]
    · simp [n, pad]
    · simp [m, pad, ha, hd]
    · simp [n, pad, ha, hb, hc]
    · simp [m, n, pad]
      linarith
  have hmn : m = n := add_right_cancel heq
  have hh : a ∈ n := hmn ▸ (by simp [m])
  have hac : a = c := by
    simpa [n, hab] using hh
  exact ⟨hac, by omega⟩

/-- Fixing a nonzero competition displacement leaves at most two possible
uncancelled positive offsets. -/
theorem card_uncancelled_positive (P : Finset ℤ) (hP : FourSumUnique P) (δ : ℤ) :
    (P.filter fun p => ∃ i ∈ P, ∃ j ∈ P, ∃ k ∈ P, p ≠ j ∧ p ≠ k ∧ δ = p + i - j - k).card ≤ 2 := by
  classical
  let E := P.filter fun p => ∃ i ∈ P, ∃ j ∈ P, ∃ k ∈ P, p ≠ j ∧ p ≠ k ∧ δ = p + i - j - k
  by_cases hE : E.Nonempty
  · obtain ⟨r, hr⟩ := hE
    obtain ⟨hr₀, u, hu, v, hv, w, hw, _, _, hrδ⟩ := Finset.mem_filter.mp hr
    have hsub : E ⊆ {r, u} := by
      intro p hp
      obtain ⟨hp₀, i, hi, j, hj, k, hk, hpj, hpk, hpδ⟩ := Finset.mem_filter.mp hp
      let m : Multiset ℤ := {p, i, v, w}
      let n : Multiset ℤ := {r, u, j, k}
      have heq : m = n := by
        apply hP
        · simp [m]
        · simp [n]
        · simp [m, hp₀, hi, hv, hw]
        · simp [n, hr₀, hu, hj, hk]
        · simp [m, n]
          linarith
      have hp' : p ∈ n := heq ▸ (by simp [m])
      simpa [n, hpj, hpk] using hp'
    exact (Finset.card_le_card hsub).trans (by
      have hh := Finset.card_insert_le r ({u} : Finset ℤ)
      simpa only [Finset.card_singleton] using hh)
  · change E.card ≤ 2
    rw [Finset.not_nonempty_iff_eq_empty.mp hE]
    decide

def Nearby (P : Finset ℤ) (k l : ℤ) : Prop := ∃ p ∈ P, ∃ q ∈ P, l - k = p - q

theorem Nearby.symm {P : Finset ℤ} {k l : ℤ} (h : Nearby P k l) : Nearby P l k := by
  obtain ⟨p, hp, q, hq, he⟩ := h
  exact ⟨q, hq, p, hp, by omega⟩

theorem common_origin {P : Finset ℤ} (hP : FourSumUnique P) {k l s t : ℤ}
    (hk : k - s ∈ P) (hl : l - s ∈ P) (hk' : k - t ∈ P) (hl' : l - t ∈ P)
    (hne : k ≠ l) : s = t := by
  have hd := difference_unique hP hk hl hk' hl' (by omega : k-s ≠ l-s) (by ring)
  omega

structure Contest where
  eligible : ℤ → Prop
  offsetAllowed : ℤ → Prop
  stable : ℤ → ℤ → Prop
  score : ℤ → ℤ → ℕ

structure Contest.Passing (C : Contest) (P : Finset ℤ) (cut origin : ℤ) : Prop where
  offset : cut - origin ∈ P
  eligible : C.eligible origin
  unique : ∀ s, cut - s ∈ P → C.eligible s → s = origin
  allowed : C.offsetAllowed (cut - origin)
  stable : C.stable cut origin

structure Contest.Selected (C : Contest) (P : Finset ℤ) (cut origin : ℤ) : Prop where
  passes : C.Passing P cut origin
  wins : ∀ k s, Nearby P cut k → s ≠ origin → C.Passing P k s →
    C.score cut origin < C.score k s

theorem Contest.Selected.same_nearby {C : Contest} {P : Finset ℤ} {k l s t : ℤ}
    (hk : C.Selected P k s) (hl : C.Selected P l t) (hclose : Nearby P k l) : s = t := by
  by_contra hn
  exact Nat.lt_asymm (hk.wins l t hclose (Ne.symm hn) hl.passes)
    (hl.wins k s hclose.symm hn hk.passes)

theorem Contest.selected_unique_at_ineligible {C : Contest} {P : Finset ℤ}
    (hP : FourSumUnique P) {s k l t u : ℤ} (hs : ¬ C.eligible s)
    (hk : k - s ∈ P) (hl : l - s ∈ P) (hk' : C.Selected P k t) (hl' : C.Selected P l u) :
    k = l ∧ t = u := by
  have hclose : Nearby P k l := ⟨l - s, hl, k - s, hk, by ring⟩
  have htu := hk'.same_nearby hl' hclose
  refine ⟨?_, htu⟩
  by_contra hkl
  have hst := common_origin hP hk hl hk'.passes.offset (htu ▸ hl'.passes.offset) hkl
  exact hs (hst.symm ▸ hk'.passes.eligible)

structure FirstSurvives (C₁ C₂ : Contest) (P : Finset ℤ) (k s : ℤ) : Prop where
  selected : C₁.Selected P k s
  no_other : ∀ h, k - h ∈ P → ¬ C₂.eligible h

structure SecondSurvives (C₁ C₂ : Contest) (P : Finset ℤ) (k s : ℤ) : Prop where
  selected : C₂.Selected P k s
  no_other : ∀ h, k - h ∈ P → ¬ C₁.eligible h
  common_origin : ∀ k' h, Nearby P k k' → C₁.Selected P k' h → k' - s ∈ P

theorem FirstSurvives.true_origin {C₁ C₂ : Contest} {P : Finset ℤ} {k s t : ℤ}
    (h : FirstSurvives C₁ C₂ P k t) (hs : k - s ∈ P)
    (he : C₁.eligible s ∨ C₂.eligible s) : s = t := by
  rcases he with he | he
  · exact h.selected.passes.unique s hs he
  · exact (h.no_other s hs he).elim

theorem SecondSurvives.true_origin {C₁ C₂ : Contest} {P : Finset ℤ} {k s t : ℤ}
    (h : SecondSurvives C₁ C₂ P k t) (hs : k - s ∈ P)
    (he : C₁.eligible s ∨ C₂.eligible s) : s = t := by
  rcases he with he | he
  · exact (h.no_other s hs he).elim
  · exact h.selected.passes.unique s hs he

/-- A first-family contact excludes every second-family selection at an ineligible origin. -/
theorem second_family_excluded_by_contact {C₁ C₂ : Contest} {P : Finset ℤ}
    (hP : FourSumUnique P) {s k k₀ t h : ℤ} (hs : ¬ C₂.eligible s)
    (hk : k - s ∈ P) (hk₀ : k₀ - s ∈ P) (hcontact : C₁.Selected P k₀ h)
    (hsecond : SecondSurvives C₁ C₂ P k t) : False := by
  by_cases he : k = k₀
  · subst k₀
    exact hsecond.no_other h hcontact.passes.offset hcontact.passes.eligible
  · have hclose : Nearby P k k₀ := ⟨k₀ - s, hk₀, k - s, hk, by ring⟩
    have hk₀' := hsecond.common_origin k₀ h hclose hcontact
    have hst := common_origin hP hk hk₀ hsecond.selected.passes.offset hk₀' he
    exact hs (hst.symm ▸ hsecond.selected.passes.eligible)


private noncomputable def differenceLoss (P : Finset ℤ) (δ : ℤ) : Finset ℤ :=
  P.filter fun p => ∃ p' ∈ P, p ≠ p' ∧ δ = p - p'

private theorem card_differenceLoss (P : Finset ℤ) (hP : FourSumUnique P) (δ : ℤ) :
    (differenceLoss P δ).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha c hc
  obtain ⟨ha, b, hb, hab, he₁⟩ := Finset.mem_filter.mp ha
  obtain ⟨hc, d, hd, _, he₂⟩ := Finset.mem_filter.mp hc
  exact (difference_unique hP ha hb hc hd hab (he₁.symm.trans he₂)).1

private noncomputable def competitionLoss (P : Finset ℤ) (δ : ℤ) : Finset ℤ :=
  P.filter fun p => ∃ i ∈ P, ∃ j ∈ P, ∃ k ∈ P, p ≠ j ∧ p ≠ k ∧ δ = p + i - j - k

set_option maxHeartbeats 800000 in
/-- Shift sparsity bounds the number of lost second-family copies once same-offset
competitors are ordered in favor of the true origin. -/
theorem card_lost_second (C₁ C₂ : Contest) (P copies D : Finset ℤ) (hP : FourSumUnique P)
    (copies_sub : copies ⊆ P) {s : ℤ} (hs : C₂.eligible s) (hs₁ : ¬ C₁.eligible s)
    (hdistinct : ∀ p, C₂.offsetAllowed p → ¬ C₁.offsetAllowed p)
    (hslot : ∀ p ∈ copies, C₂.offsetAllowed p ∧ C₂.stable (s + p) s)
    (hclose : ∀ t, t ≠ s → C₁.eligible t ∨ C₂.eligible t →
      ∀ p ∈ P, ∀ i ∈ P, ∀ j ∈ P, ∀ k ∈ P, t - s = p + i - j - k → t - s ∈ D)
    (hpriority : ∀ p ∈ copies, ∀ k t, Nearby P (s+p) k → t ≠ s → C₂.Passing P k t → k-t = p →
      C₂.score (s+p) s < C₂.score k t) :
    (copies.filter fun p => ¬ SecondSurvives C₁ C₂ P (s + p) s).card ≤ 3 * D.card := by
  classical
  let bad := D.biUnion fun δ => differenceLoss P δ ∪ competitionLoss P δ
  have hcard : bad.card ≤ 3 * D.card := by
    have h := Finset.card_biUnion_le_card_mul D (fun δ => differenceLoss P δ ∪ competitionLoss P δ) 3
      fun δ _ => (Finset.card_union_le _ _).trans
        (Nat.add_le_add (card_differenceLoss P hP δ) (card_uncancelled_positive P hP δ))
    simpa only [Nat.mul_comm] using h
  refine (Finset.card_le_card (show (copies.filter fun p => ¬ SecondSurvives C₁ C₂ P (s+p) s)
      ⊆ bad from ?_)).trans hcard
  intro p hp
  obtain ⟨hp, hfail⟩ := Finset.mem_filter.mp hp
  by_contra hbad
  apply hfail
  have hpP := copies_sub hp
  have hnoextra (t : ℤ) (ht : s + p - t ∈ P) (hte : C₁.eligible t ∨ C₂.eligible t) : t = s := by
    by_contra hn
    have hδ : t - s ∈ D := hclose t hn hte p hpP p hpP p hpP (s + p - t) ht (by ring)
    have hp' : p ∈ differenceLoss P (t - s) := Finset.mem_filter.mpr
      ⟨hpP, s + p - t, ht, by omega, by ring⟩
    exact hbad (Finset.mem_biUnion.mpr ⟨_, hδ, Finset.mem_union_left _ hp'⟩)
  have hnocross (k t i j : ℤ) (hi : i ∈ P) (hj : j ∈ P) (hk : k - (s+p) = i-j)
      (ht : k - t ∈ P) (hne : t ≠ s) (hte : C₁.eligible t ∨ C₂.eligible t)
      (hpj : p ≠ j) (hpt : p ≠ k - t) : False := by
    have he : t - s = p + i - j - (k - t) := by omega
    have hδ : t - s ∈ D := hclose t hne hte p hpP i hi j hj (k-t) ht he
    have h' : p ∈ competitionLoss P (t - s) :=
      Finset.mem_filter.mpr ⟨hpP, i, hi, j, hj, k-t, ht, hpj, hpt, he⟩
    exact hbad (Finset.mem_biUnion.mpr ⟨_, hδ, Finset.mem_union_right _ h'⟩)
  have hpasses : C₂.Passing P (s + p) s :=
    ⟨by simpa only [add_sub_cancel_left] using hpP, hs,
      fun t ht he => hnoextra t ht (Or.inr he),
      by simpa only [add_sub_cancel_left] using (hslot p hp).1, (hslot p hp).2⟩
  refine ⟨⟨hpasses, ?_⟩, ?_, ?_⟩
  · intro k t hnear hts ht
    by_cases hp' : k - t = p
    · exact hpriority p hp k t hnear hts ht hp'
    · obtain ⟨i, hi, j, hj, he⟩ := hnear
      have hpj : p ≠ j := by
        rintro rfl
        have h : k - s = i := by omega
        exact hts ((ht.unique s (h ▸ hi) hs).symm)
      exact (hnocross k t i j hi hj he ht.offset hts (Or.inr ht.eligible) hpj (Ne.symm hp')).elim
  · intro t ht he
    exact hs₁ ((hnoextra t ht (Or.inl he)) ▸ he)
  · intro k t hnear ht
    obtain ⟨i, hi, j, hj, he⟩ := hnear
    by_cases hpj : p = j
    · have h : k - s = i := by omega
      exact h ▸ hi
    · have htt : t ≠ s := fun h => hs₁ (h ▸ ht.passes.eligible)
      have hpt : p ≠ k - t := by
        intro h
        exact hdistinct p (hslot p hp).1 (h.symm ▸ ht.passes.allowed)
      exact (hnocross k t i j hi hj he ht.passes.offset htt (Or.inl ht.passes.eligible) hpj hpt).elim

end EpisodeCompetition
end StarHeight
