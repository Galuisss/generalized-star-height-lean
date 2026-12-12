module

public import StarHeight.EpisodeTerminal

@[expose] public section

namespace StarHeight.DeepEvalLocal

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint

variable {α V : Type*} [AddCommGroup V]
variable {A : Parameters α V}

private theorem restart_window (S : Scale) {base : ℤ} (q : Option ℤ)
    (hw : 0 < S.width)
    (hq : ∀ p, q = some p → base + S.restartLength - 27 * S.width ≤ p) :
    base + S.stop ≤ S.restartEnd base q := by
  cases q with
  | none =>
    change base + (S.restartLength - 12 * S.width) ≤ base + S.restartLength
    omega
  | some p =>
    have hl := hq p rfl
    simp only [Scale.restartEnd]
    split_ifs <;> unfold Scale.stop at * <;> omega

private theorem marked_window (S : Scale) (base : ℤ) (q : Option ℤ) (hw : 0 < S.width) :
    base + S.stop ≤ S.markedEnd base q := by
  cases q with
  | none =>
    change base + (S.restartLength - 12 * S.width) ≤ base + S.restartLength
    omega
  | some p =>
    unfold Scale.markedEnd
    split <;> unfold Scale.stop at * <;> omega

private theorem unmarked_window (B : A.Bounds) {base q b : ℤ}
    (he : A.scale.unmarkedEnd base q = some b) :
    base + A.scale.stop + 2 * A.scale.width ≤ b := by
  have hw := B.width_pos A
  simp only [Scale.unmarkedEnd] at he
  split at he
  · have hr := Int.emod_nonneg
      (q - base - (q - base) % A.scale.modulus * A.scale.stride) hw.ne'
    obtain rfl := Option.some.inj he
    unfold Scale.stop Scale.roundState
    omega
  · rename_i hlo
    split at he
    · obtain rfl := Option.some.inj he
      have hM : 0 < A.scale.modulus := A.same_modulus ▸ A.searches.B_pos
      have hr := mul_nonneg (Int.emod_nonneg (q - base) hM.ne') B.stride_pos.le
      unfold Scale.lower at hlo
      unfold Scale.stop
      omega
    · simp at he

private theorem marked_congr (B : A.Bounds) {f f' : ℤ → α} {s l b m : ℤ}
    (H : A.HeadVisible s l b) (he : AgreesOn f f' l b) (hm : A.η f s = some m)
    (hz : A.ζ f s = A.ζ f' s) (hb : (A.marked f s m).ending ≤ b) :
    A.marked f s m = A.marked f' s m := by
  have hel := ((EndSearch.search_some A.searches.B_pos A.searches.S_nonneg).mp hm).1
  have hmb := abs_le.mp (hel.2.trans (EndSearch.width_bounds A.searches.B_pos A.searches.S_nonneg).2)
  let z := m + A.auxiliary
  have hL : l ≤ z := by dsimp [z]; have := H.aux_left; omega
  have hR : z + A.adjustLength ≤ b := by dsimp [z]; have := H.aux_right; omega
  have hseed := A.adjustmentSeed_congr (z := z) (fun x hx hx' => he x (hL.trans hx) (hx'.trans_le hR))
  change A.adjustmentSeed f (m + A.auxiliary) = A.adjustmentSeed f' (m + A.auxiliary) at hseed
  unfold marked at hb ⊢
  dsimp only at hb ⊢
  rw [← hseed, ← hz]
  cases h : A.adjustmentSeed f (m + A.auxiliary) with
  | none => rfl
  | some v =>
    simp only [h, Option.map_some, Option.getD_some, Option.bind_some] at hb ⊢
    let base := A.normalize v (A.scale.markedBase s m)
    have hstop := (marked_window A.scale base (A.nextMismatch f v z base) (B.width_pos A)).trans hb
    have hq : A.nextMismatch f v z base = A.nextMismatch f' v z base :=
      mismatch_congr (fun x hx hx' => he x (hL.trans hx) (hx'.trans_le hstop))
    exact congrArg (fun q => Result.mk true (some m) (some v) base q
      ((A.ζ f s).getD m) (A.scale.markedEnd base q) False) hq

set_option maxHeartbeats 700000 in
/-- Evaluation at an absorbed origin is determined by the physical letters
through its reported endpoint. -/
theorem evaluate_congr_at_end (B : A.Bounds) {f f' : ℤ → α} {s l b : ℤ}
    (H : A.HeadVisible s l b) (hAdj : (A.adjustLength : ℤ) ≤ 2 * A.scale.width)
    (he : AgreesOn f f' l b) (hend : (A.evaluate f s).ending ≤ b)
    (hhead : A.headFault f s ↔ A.headFault f' s)
    (hcontact : A.contactBase f s = A.contactBase f' s) :
    A.evaluate f s = A.evaluate f' s := by
  have ⟨hηeq, hζeq⟩ := A.searches.searches_congr H.search he
  change A.η f s = A.η f' s at hηeq
  change A.ζ f s = A.ζ f' s at hζeq
  cases hη : A.η f s with
  | some m =>
    have hm' := hηeq.symm.trans hη
    rw [A.evaluate_marked hη, A.evaluate_marked hm']
    exact marked_congr B H he hη hζeq (by rwa [A.evaluate_marked hη] at hend)
  | none =>
    have hη' := hηeq.symm.trans hη
    have hL := H.search.2.2.1
    have hR := H.search.2.2.2
    obtain ⟨v, hv, hvEq⟩ := A.evaluate_unmarked hη
    have hsv := A.seed_congr (z := A.center s) (fun z hz hz' => he z (hL.trans hz) (hz'.trans_le hR))
    have hv' := hsv.symm.trans hv
    have hvEq' : A.evaluate f' s = A.unmarked f' s v := by simp only [evaluate, hη', hv']
    let base := A.normalize v s
    have hstop : base + A.scale.stop ≤ b := by
      have hlen := (A.length_bounds B f s).1
      have hw := B.width_pos A
      have hx := (B.normalization v s).2
      dsimp only [base, Scale.stop]
      omega
    have hq : A.nextMismatch f v (A.center s) base = A.nextMismatch f' v (A.center s) base :=
      mismatch_congr (fun z hz hz' => he z (hL.trans hz) (hz'.trans_le hstop))
    have hrestart (hr : A.evaluate f s = A.restart f s v base)
        (hl : ∀ p, A.nextMismatch f v (A.center s) (A.restart f s v base).base = some p →
          base + A.scale.restartLength - 20 * A.scale.width ≤ p) :
        A.restart f s v base = A.restart f' s v base := by
      let base' := (A.restart f s v base).base
      have hBase : base' ≤ s + A.scale.width := by
        dsimp only [base', restart]
        have h₁ := (B.normalization v s).2
        have hw := B.width_pos A
        split_ifs
        · dsimp only [base]; omega
        · cases hh : A.contactBase f s with
          | none =>
            simp only [Option.getD_none, base]
            omega
          | some w => exact (B.contact f s w hh).2
      have hBase' := (B.normalization v s).1
      have hN := B.bound_le_width
      have hw := B.width_pos A
      have hEnd : A.scale.restartEnd base' (A.nextMismatch f v (A.center s) base') ≤ b := by
        change (A.restart f s v base).ending ≤ b
        rwa [← hr]
      have hCut := restart_window A.scale (base := base') (A.nextMismatch f v (A.center s) base') hw
        (fun p hp => by have h := hl p hp; dsimp only [base] at h; omega)
      have hQ : A.nextMismatch f v (A.center s) base' = A.nextMismatch f' v (A.center s) base' :=
        mismatch_congr (fun z hz hz' => he z (hL.trans hz) (hz'.trans_le (hCut.trans hEnd)))
      unfold restart
      rw [← hhead, ← hcontact]
      exact congrArg (fun q => Result.mk false none (some v) base' q s
        (A.scale.restartEnd base' q) False) hQ
    cases hq₀ : A.nextMismatch f v (A.center s) base with
    | none =>
      have hq₁ : A.nextMismatch f' v (A.center s) (A.normalize v s) = none := hq.symm.trans hq₀
      change A.nextMismatch f v (A.center s) (A.normalize v s) = none at hq₀
      have hr : A.evaluate f s = A.restart f s v base := by rw [hvEq]; simp only [unmarked, hq₀, base]
      have heq := hrestart hr (fun p hp => by
        have h := mismatch_found_after_none hq₀ hp
        unfold Scale.stop at h
        have hw := B.width_pos A
        omega)
      rw [hvEq, hvEq']
      simpa only [unmarked, hq₀, hq₁] using heq
    | some q =>
      have hq₁ : A.nextMismatch f' v (A.center s) (A.normalize v s) = some q := hq.symm.trans hq₀
      change A.nextMismatch f v (A.center s) (A.normalize v s) = some q at hq₀
      cases hb : A.scale.unmarkedEnd (A.normalize v s) q with
      | none =>
        have hr : A.evaluate f s = A.restart f s v base := by
          rw [hvEq]; simp only [unmarked, hq₀, hb, base]
        have heq := hrestart hr (fun p hp => by
          have hqp := mismatch_same_after hq₀ hp
          subst p
          have hU : A.scale.upper ((q - base) % A.scale.modulus) ≤ q - base := by
            simp only [Scale.unmarkedEnd] at hb
            split at hb
            · cases hb
            · split at hb
              · cases hb
              · apply le_of_not_gt
                assumption
          have hM : 0 < A.scale.modulus := A.same_modulus ▸ A.searches.B_pos
          have hres := mul_nonneg (Int.emod_nonneg (q - base) hM.ne') B.stride_pos.le
          unfold Scale.upper at hU
          omega)
        rw [hvEq, hvEq']
        simpa only [unmarked, hq₀, hq₁, hb] using heq
      | some k =>
        have hb' : k ≤ b := by simpa only [hvEq, unmarked, hq₀, hb] using hend
        have hql := mismatch_found hq₀
        have hqR : q + A.adjustLength ≤ b := by
          have hw := unmarked_window B hb
          omega
        have hSeed := A.adjustmentSeed_congr (z := q)
          (fun z hz hz' => he z (hL.trans (hql.1.2.1.trans hz)) (hz'.trans_le hqR))
        rw [hvEq, hvEq']
        simp only [unmarked, hq₀, hq₁, hb, hζeq, adjustedAnchor, hSeed]

end StarHeight.DeepEvalLocal
