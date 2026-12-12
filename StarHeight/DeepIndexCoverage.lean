module

public import StarHeight.DeepFilter

@[expose] public section

namespace StarHeight.DeepIndexCoverage

open EpisodeDeep DeepFilter
open scoped Classical

variable {V ι : Type*} [AddCommGroup V]

noncomputable def competitors (copies indices : Finset ι) : Finset (ι × ι) :=
  (copies ×ˢ indices).filter (fun p => p.1 ≠ p.2)

def BadPairClock (C : Scales) (φ : ℤ →+ V) (W : Set V) (P : Positions ι)
    (base : ℤ) (O : Observation) (ij : ι × ι) : Prop :=
  ∃ anchor ∈ O.anchors, ∃ c ∈ ({0, P.clockCorrection ij.2} : Finset ℤ),
    φ (anchor - (base + P.offset ij.1) + P.offset ij.2 + c - C.lag) ∈ W

def BadEarlyClock (C : Scales) (φ : ℤ →+ V) (W : Set V) (P : Positions ι)
    (early : Finset ℤ) (base : ℤ) (O : Observation) (i : ι) : Prop :=
  ∃ p ∈ early, ∃ anchor ∈ O.anchors, φ (anchor - (base + P.offset i) + p - C.lag) ∈ W

/-- The three false-index tests and the three early vetoes remove at most
four indices in addition to the two clock budgets. -/
theorem find_unambiguous_index (C : Scales) (φ : ℤ →+ V) (W : Set V) (P : Positions ι)
    (copies indices : Finset ι) (early : Finset ℤ) (base : ℤ) (O : Observation)
    (hSub : copies ⊆ indices) (Pbudget Ebudget : ℕ) {width : ℤ}
    (hWide : ∀ p ∈ early, ∀ q ∈ early, |p - q| ≤ width)
    (hN : ∀ a ∈ competitors copies indices, ∀ b ∈ competitors copies indices, a ≠ b →
      ¬ CloseMod C.N (2 * C.G) ((P.offset a.2 - P.offset a.1) - (P.offset b.2 - P.offset b.1)))
    (hEll : ∀ a ∈ competitors copies indices, ∀ b ∈ competitors copies indices, a ≠ b →
      ¬ CloseMod C.ell (2 * C.tolerance)
        ((P.offset a.2 - P.offset a.1) - (P.offset b.2 - P.offset b.1)))
    (hPclock : ((competitors copies indices).filter (BadPairClock C φ W P base O)).card ≤ Pbudget)
    (hVetoN : ∀ a ∈ copies, ∀ b ∈ copies, a ≠ b →
      ¬ CloseMod C.N (2 * (2 * C.G) + width) ((-P.offset a) - (-P.offset b)))
    (hVetoEll : ∀ a ∈ copies, ∀ b ∈ copies, a ≠ b →
      ¬ CloseMod C.ell (2 * C.tolerance + width) ((-P.offset a) - (-P.offset b)))
    (hEclock : (copies.filter (BadEarlyClock C φ W P early base O)).card ≤ Ebudget)
    (hTrue : ∀ i ∈ copies, Retains C φ W P (base + P.offset i) O i)
    (hCount : 4 + Pbudget + Ebudget < copies.card) :
    ∃ i ∈ copies, Decodes C φ W P indices early (base + P.offset i) O i := by
  classical
  let d := O.position - base
  let pairs := competitors copies indices
  let falsePairs := pairs.filter (fun ij => Retains C φ W P (base + P.offset ij.1) O ij.2)
  let falseCopies := falsePairs.image Prod.fst
  let badN := copies.filter (fun i => ∃ p ∈ early, CloseMod C.N (2 * C.G) (d + (-P.offset i) + p))
  let badEll := copies.filter (fun i => ∃ p ∈ early, CloseMod C.ell C.tolerance (d + (-P.offset i) + p))
  let badClock := copies.filter (BadEarlyClock C φ W P early base O)
  have hcN : badN.card ≤ 1 :=
    card_close_with_offsets copies (fun i => -P.offset i) early hWide hVetoN
  have hcEll : badEll.card ≤ 1 :=
    card_close_with_offsets copies (fun i => -P.offset i) early hWide hVetoEll
  have hBad : falseCopies.card ≤ 2 + Pbudget := by
    apply Finset.card_image_le.trans
    have hsub : falsePairs ⊆ pairs.filter (fun ij =>
        CloseMod C.N C.G (d + (P.offset ij.2 - P.offset ij.1)) ∨
        CloseMod C.ell C.tolerance (d + (P.offset ij.2 - P.offset ij.1)) ∨
          BadPairClock C φ W P base O ij) := by
      intro ij hi
      obtain ⟨hp, anchor, ha, he⟩ := Finset.mem_filter.mp hi
      apply Finset.mem_filter.mpr
      refine ⟨hp, ?_⟩
      have ee : d + (P.offset ij.2 - P.offset ij.1) =
          O.position - (base + P.offset ij.1) + P.offset ij.2 := by dsimp [d]; ring
      rw [ee]
      rcases he with h | h | ⟨c, hc, hb⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨anchor, ha, c, hc, hb⟩)
    exact (Finset.card_le_card hsub).trans (false_pair_count pairs P.offset
      (BadPairClock C φ W P base O) C.N C.ell C.G C.tolerance d Pbudget hN hEll hPclock)
  let bad := ((falseCopies ∪ badN) ∪ badEll) ∪ badClock
  have hb : bad.card < copies.card := by
    have h₁ := Finset.card_union_le falseCopies badN
    have h₂ := Finset.card_union_le (falseCopies ∪ badN) badEll
    have h₃ := Finset.card_union_le ((falseCopies ∪ badN) ∪ badEll) badClock
    dsimp only [bad]
    change badClock.card ≤ Ebudget at hEclock
    omega
  obtain ⟨i, hi, hNotBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hb
  refine ⟨i, hi, hSub hi, hTrue i hi, ?_, ?_⟩
  · intro j hj he
    by_contra hne
    apply hNotBad
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    refine ⟨(i,j), Finset.mem_filter.mpr ⟨?_, he⟩, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, Ne.symm hne⟩
  · rintro ⟨p, hp, a, ha, h | h | ⟨u, hu, he⟩⟩
    · apply hNotBad
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨hi, p, hp, ?_⟩
      convert h using 1
      dsimp [d]
      ring
    · apply hNotBad
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨hi, p, hp, ?_⟩
      convert h using 1
      dsimp [d]
      ring
    · apply hNotBad
      apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      have hu' : u = 0 := by simpa using hu
      exact ⟨hi, p, hp, a, ha, by simpa [hu'] using he⟩

end StarHeight.DeepIndexCoverage
