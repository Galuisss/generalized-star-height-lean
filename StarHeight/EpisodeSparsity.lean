module

public import StarHeight.EpisodeTerminal

@[expose] public section

namespace StarHeight
namespace EpisodeTerminal

open OAI.GeneralizedStarHeight
open EpisodeLocal EpisodeEndpoint
open scoped Classical

variable {α V ι : Type*} [AddCommGroup V] (A : Parameters α V)

private theorem card_grouped_return (S : Finset ι) (m : ι → Option ℤ) (p : ι → Prop) (K L : ℕ)
    (hM : (returnedPositions S m).card ≤ K)
    (hvalid : ∀ i ∈ S, p i → ∃ q, m i = some q)
    (hcount : ∀ q ∈ returnedPositions S m, (S.filter fun i => m i = some q ∧ p i).card ≤ L) :
    (S.filter p).card ≤ K * L := by
  have hsub : S.filter p ⊆ (returnedPositions S m).biUnion (fun q => S.filter
      fun i => m i = some q ∧ p i) := by
    intro i hi
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hi
    obtain ⟨q, hq⟩ := hvalid i hi hp
    exact Finset.mem_biUnion.mpr ⟨q, mem_returnedPositions.mpr ⟨i, hi, hq⟩,
      Finset.mem_filter.mpr ⟨hi, hq, hp⟩⟩
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_biUnion_le_card_mul _ _ _ hcount).trans (Nat.mul_le_mul_right _ hM))

private theorem residue_separation (B q s : ℤ) (u v : ℤ) (h : u % B ≠ v % B) :
    (q - (s + u)) % B ≠ (q - (s + v)) % B := by
  intro he
  have hh := (show Int.ModEq B (q - (s+u)) (q - (s+v)) from he).sub_left (q-s)
  apply h
  change Int.ModEq B u v
  convert hh using 1 <;> ring

set_option maxHeartbeats 1200000 in
/-- The local searches, terminal references, clock and rounding faults give one
uniform bound for the union of the head exceptions and regular exceptions. -/
theorem terminal_sparsity (H : A.Bounds) (f : ℤ → α) (S : Finset ι) (t : ℤ) (δ : ι → ℤ)
    (h : ℤ) (C K : ℕ) (h₀ : 0 ≤ h) (hspan : 0 ≤ A.span)
    (hδ : ∀ i ∈ S, |δ i| ≤ h)
    (hmod : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ i % A.searches.B ≠ δ j % A.searches.B)
    (hsl : 2*h + 2*A.span < A.searches.S)
    (hsweep : 2*h + (A.searches.B-1)*A.searches.S + 2*A.span < A.searches.d)
    (hover : (A.searches.d : ℤ)^2 + 2*h ≤ A.searches.K)
    (hrange : 2*h + 2*A.normalizationBound + 2*(A.span + A.normalizationBound) < A.scale.stride)
    (hN : A.scale.width ∣ A.scale.restartLength)
    (hnorm : ∀ v s, A.scale.modulus ∣ A.normalize v s - s)
    (hclock : ∀ q, (S.filter fun i => A.clock (q - ((t+δ i) + A.lag)) ∈ A.badClock).card ≤ C)
    (hlocal : (S.filter fun i => A.localFault f ((t+δ i) + A.lag)).card ≤ K) :
    (S.filter fun i => A.headFault f (t+δ i) ∨ A.exceptional f (t+δ i)).card ≤
      K + 8 + 4*C := by
  let origin (i : ι) := t + δ i
  let E := A.scale
  have hW := H.width_pos A
  have hB : 0 < E.modulus := A.same_modulus ▸ A.searches.B_pos
  have hsep : MarkerSearch.Separated (A.searches.rule.markers f) A.searches.d :=
    A.searches.rule.separated f
  have hsweep' : 2*h + (A.searches.B-1)*A.searches.S < A.searches.d := by omega
  have hcent (i) : A.center (origin i) = A.center t + δ i := by dsimp [origin, Parameters.center]; ring
  have hmod0 (i) (hi : i ∈ S) (j) (hj : j ∈ S) (hne : i ≠ j) :
      δ i % E.modulus ≠ δ j % E.modulus := by simpa [E, ← A.same_modulus] using hmod i hi j hj hne
  have hhδ (i j) (hi : i ∈ S) (hj : j ∈ S) : |δ i - δ j| ≤ 2*h := by
    have hi' := abs_le.mp (hδ i hi)
    have hj' := abs_le.mp (hδ j hj)
    exact abs_le.mpr ⟨by omega, by omega⟩
  have hover' (i j) (hi : i ∈ S) (hj : j ∈ S) :
      (A.searches.d : ℤ)^2 ≤ A.searches.K - |A.center (origin i) - A.center (origin j)| := by
    rw [hcent, hcent, add_sub_add_left_eq_sub]
    have h := hhδ i j hi hj
    omega
  have hwide : (A.searches.B - 1) * A.searches.S ≤ 2 * A.searches.d := by
    have hd : 0 ≤ (A.searches.d : ℤ) := by positivity
    omega
  let Z := S.filter fun i => A.terminalUnstable f (origin i)
  let Loc := S.filter fun i => A.localFault f (origin i + A.lag)
  let HeadClock := S.filter fun i => ∃ q, A.ζ f (origin i) = some q ∧
    A.clock (q - (origin i+A.lag)) ∈ A.badClock
  let Round := S.filter fun i => A.markerRoundingFault f (origin i)
  let EndClock := S.filter fun i => (A.evaluate f (origin i)).regular = true ∧
    A.ζ f (origin i) = none ∧ A.clock ((A.evaluate f (origin i)).anchor - (origin i+A.lag)) ∈ A.badClock
  let EndRound := S.filter fun i => (A.evaluate f (origin i)).endFault
  have hz : Z.card ≤ 4 := by
    simpa only [Z, Parameters.terminalUnstable, hcent] using
      EndSearch.two_searches_card (a₀ := A.searches.d) (a₁ := 3*A.searches.d) (z := A.center t)
        S δ A.searches.B_pos hsl A.searches.S_nonneg hsep hsweep hδ hmod
  have heta : (returnedPositions S (fun i => A.η f (origin i))).card ≤ 3 := by
    simpa only [Parameters.η, CanonicalEpisodes.Parameters.small, hcent] using
      right_reference_count (z := A.center t) (a := A.searches.d) S δ hsep
        A.searches.B_pos A.searches.S_nonneg hsweep' hδ
  have hzeta : (returnedPositions S (fun i => A.ζ f (origin i))).card ≤ 3 := by
    simpa only [Parameters.ζ, CanonicalEpisodes.Parameters.large, hcent] using
      right_reference_count (z := A.center t) (a := 3*A.searches.d) S δ hsep
        A.searches.B_pos A.searches.S_nonneg hsweep' hδ
  have hHeadClock : HeadClock.card ≤ 3*C := by
    let p (i : ι) := ∃ q, A.ζ f (origin i) = some q ∧ A.clock (q-(origin i+A.lag)) ∈ A.badClock
    have hcount (q : ℤ) :
        (S.filter fun i => A.ζ f (origin i) = some q ∧ p i).card ≤ C := by
      have hsub : (S.filter fun i => A.ζ f (origin i) = some q ∧ p i) ⊆
          S.filter (fun i => A.clock (q-(origin i+A.lag)) ∈ A.badClock) := by
        intro i hi
        obtain ⟨hi, hq, a, ha, hW⟩ := Finset.mem_filter.mp hi
        obtain rfl := Option.some.inj (hq.symm.trans ha)
        exact Finset.mem_filter.mpr ⟨hi,hW⟩
      exact (Finset.card_le_card hsub).trans (hclock q)
    have hc := card_grouped_return S (fun i => A.ζ f (origin i)) p 3 C hzeta
      (fun i _ ⟨q,hq,_⟩ => ⟨q,hq⟩) (fun q _ => by
        refine le_trans ?_ (hcount q)
        apply Finset.card_le_card
        intro i hi
        have hh : i ∈ S ∧ (A.ζ f (origin i) = some q ∧ p i) := by
          simpa only [Finset.mem_filter] using hi
        simpa only [Finset.mem_filter] using hh)
    refine le_trans ?_ hc
    apply Finset.card_le_card
    intro i hi
    simpa only [HeadClock, Finset.mem_filter, p] using hi
  have hRound : Round.card ≤ 3 := by
    have hc : Round.card ≤ 3*1 := by
      unfold Round
      refine card_grouped_return S (fun i => A.η f (origin i))
        (fun i => A.markerRoundingFault f (origin i)) 3 1 heta ?_ ?_
      · rintro i _ ⟨q, hq, _⟩
        exact ⟨q,hq⟩
      · intro q _
        let r (i : ι) := q - origin i
        have hp (i j) (hi : i ∈ S) (hj : j ∈ S) : |r i-r j| ≤ 2*h := by
          dsimp [r, origin]
          rw [show q-(t+δ i)-(q-(t+δ j)) = δ j-δ i by ring]
          exact hhδ j i hj hi
        have hb : 2*h + 2*A.span < E.stride := by
          have := H.bound_nonneg
          change _ < E.stride at hrange
          omega
        have hcount := card_rounding_faults S r hB H.stride_pos hb (fun i hi j hj => hp i j hi hj)
          (fun i hi j hj hne => residue_separation E.modulus q t (δ i) (δ j) (hmod0 i hi j hj hne))
        rw [← H.width] at hcount
        apply (Finset.card_le_card ?_).trans hcount
        intro i hi
        obtain ⟨hi, hq, a, ha, hW⟩ := Finset.mem_filter.mp hi
        obtain rfl := Option.some.inj (hq.symm.trans ha)
        exact Finset.mem_filter.mpr ⟨hi,hW⟩
    omega
  have hEndClock : EndClock.card ≤ C := by
    by_cases hE : EndClock.Nonempty
    · obtain ⟨i,hi⟩ := hE
      obtain ⟨hiS, hiReg, hiζ, _⟩ := Finset.mem_filter.mp hi
      obtain ⟨v,q,hv,hq,hanchor⟩ := A.unmarked_anchor_data hwide hiζ hiReg
      have hsub : EndClock ⊆ S.filter (fun j => A.clock (A.adjustedAnchor f v q - (origin j+A.lag)) ∈ A.badClock) := by
        intro j hj
        obtain ⟨hjS, hjReg, hjζ, hW⟩ := Finset.mem_filter.mp hj
        obtain ⟨v',q',hv',hq',hanchor'⟩ := A.unmarked_anchor_data hwide hjζ hjReg
        obtain ⟨rfl,rfl⟩ := A.mismatch_common_seed hv hv' (hover' i j hiS hjS) hq hq'
        exact Finset.mem_filter.mpr ⟨hjS, by simpa only [hanchor'] using hW⟩
      exact (Finset.card_le_card hsub).trans (hclock _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hE]
      simp
  have hEndRound : EndRound.card ≤ 1 := by
    by_cases hE : EndRound.Nonempty
    · obtain ⟨i,hi⟩ := hE
      obtain ⟨hiS, hiR⟩ := Finset.mem_filter.mp hi
      obtain ⟨v,q,hv,hq,_⟩ := A.endpoint_fault_data hiR
      let r (j : ι) := q - A.normalize v (origin j)
      have hR (j : ι) (hj : j ∈ EndRound) :
          j ∈ S ∧ EpisodeDeep.CloseMod E.width (A.span + A.normalizationBound)
            (r j - (r j % E.modulus) * E.stride) := by
        obtain ⟨hjS,hjR⟩ := Finset.mem_filter.mp hj
        obtain ⟨v',q',hv',hq',hf⟩ := A.endpoint_fault_data hjR
        obtain ⟨rfl,rfl⟩ := A.mismatch_common_seed hv hv' (hover' i j hiS hjS) hq hq'
        exact ⟨hjS, A.scale.ordinaryFault_close H.bound_nonneg hW hN hf⟩
      have hp (i j) (hi : i ∈ S) (hj : j ∈ S) : |r i-r j| ≤ 2*h+2*A.normalizationBound := by
        have hii := H.normalization v (origin i)
        have hjj := H.normalization v (origin j)
        have hi' := abs_le.mp (hδ i hi)
        have hj' := abs_le.mp (hδ j hj)
        apply abs_le.mpr
        dsimp [r, origin] at hii hjj ⊢
        omega
      have hrMod (j) : r j ≡ q - (t+δ j) [ZMOD E.modulus] := by
        apply Int.modEq_iff_dvd.mpr
        convert hnorm v (origin j) using 1
        dsimp [r, origin]
        ring
      have hpMod i j (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) : r i % E.modulus ≠ r j % E.modulus := by
        intro he
        exact residue_separation _ q t _ _ (hmod0 i hi j hj hne)
          ((hrMod i).symm.trans ((show Int.ModEq E.modulus (r i) (r j) from he).trans (hrMod j)))
      have hc := card_rounding_faults S r hB H.stride_pos hrange (fun i hi j hj => hp i j hi hj) (fun i hi j hj hne => hpMod i j hi hj hne)
      rw [← H.width] at hc
      exact (Finset.card_le_card (fun j hj => Finset.mem_filter.mpr (hR j hj))).trans hc
    · rw [Finset.not_nonempty_iff_eq_empty.mp hE]
      simp
  have hsub : (S.filter fun i => A.headFault f (origin i) ∨ A.exceptional f (origin i)) ⊆
      Z ∪ Loc ∪ HeadClock ∪ Round ∪ EndClock ∪ EndRound := by
    intro i hi
    obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
    simp only [Z, Loc, HeadClock, Round, EndClock, EndRound, Finset.mem_union, Finset.mem_filter, hi, true_and]
    have hhead (h : A.headFault f (origin i)) :
        (((A.terminalUnstable f (origin i) ∨ A.localFault f (origin i+A.lag)) ∨
          (∃ q, A.ζ f (origin i) = some q ∧ A.clock (q-(origin i+A.lag)) ∈ A.badClock)) ∨
            A.markerRoundingFault f (origin i)) := by
      rcases h with hz | hl | hr | hc
      · exact Or.inl (Or.inl (Or.inl hz))
      · exact Or.inl (Or.inl (Or.inr hl))
      · exact Or.inr hr
      · exact Or.inl (Or.inr hc)
    rcases he with h | ⟨hr,h|h|h⟩
    · exact Or.inl (Or.inl (hhead h))
    · exact Or.inl (Or.inl (hhead h))
    · cases hz : A.ζ f (origin i) with
      | none => exact Or.inl (Or.inr ⟨hr,rfl,h⟩)
      | some q =>
        have hq : (A.evaluate f (origin i)).anchor = q := by
          cases hη : A.η f (origin i) with
          | some m => simp [Parameters.evaluate, hη, Parameters.marked, hz]
          | none =>
            obtain ⟨v,_,hEval⟩ := A.evaluate_unmarked hη
            rw [hEval] at hr ⊢
            cases hh : A.nextMismatch f v (A.center (origin i)) (A.normalize v (origin i)) with
            | none => simp [Parameters.unmarked, hh, Parameters.restart] at hr
            | some r =>
              cases hEnd : A.scale.unmarkedEnd (A.normalize v (origin i)) r with
              | none => simp [Parameters.unmarked, hh, hEnd, Parameters.restart] at hr
              | some b => simp [Parameters.unmarked, hh, hEnd, hz]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨q,rfl,hq ▸ h⟩)))
    · exact Or.inr h
  have h₁ := Finset.card_union_le Z Loc
  have h₂ := Finset.card_union_le (Z ∪ Loc) HeadClock
  have h₃ := Finset.card_union_le (Z ∪ Loc ∪ HeadClock) Round
  have h₄ := Finset.card_union_le (Z ∪ Loc ∪ HeadClock ∪ Round) EndClock
  have h₅ := Finset.card_union_le (Z ∪ Loc ∪ HeadClock ∪ Round ∪ EndClock) EndRound
  have hh := Finset.card_le_card hsub
  have hlo : Loc.card ≤ K := hlocal
  exact hh.trans (by omega)

end EpisodeTerminal
end StarHeight
