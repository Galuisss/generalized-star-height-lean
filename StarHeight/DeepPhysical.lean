module

public import StarHeight.DeepWordBlocks
public import StarHeight.DeepLanguage
public import StarHeight.DeepKeepGrid

@[expose] public section

namespace StarHeight.DeepPhysical

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint
open DeepHead DeepCross DeepFilter DeepStop DeepTracking DeepActual DeepReceiver
open scoped Computability

variable {α V ι : Type*} [AddCommGroup V]
variable {A : Parameters α V} {f v u : ℤ → α} {s q e : ℤ}

/-- The allowed next shapes are tested at the current cut, after the
preceding padding has been verified to be one continuation. -/
def NextMatches (A : Parameters α V) (f v : ℤ → α) (seed cut : ℤ)
    (legal : (ℤ → α) → ℤ → Prop) : Prop :=
  AgreesOn f v seed cut →
    ∀ u, ShortPeriod A.searches.d u → legal u cut →
      AgreesOn f u cut (cut + 2 * (A.adjustLength : ℤ)) → u = v

theorem padding_sound {N : ℕ} {cut b : ℤ} {legal : (ℤ → α) → ℤ → Prop}
    (hCov : ∀ (w : ℤ → α) t, legal w t ↔ legal (fun i => w (i + t)) 0)
    (hLarge : 2 * (A.adjustLength : ℤ) ≤ N) (hCut : cut ≤ b)
    (hSender : AgreesOn f v (A.center s) cut)
    (hPad : piece f cut b ∈ (DeepPads.padding A.searches.d N legal)∗)
    (hJoin : ∀ j : ℕ, cut + (j : ℤ) * N < b →
      NextMatches A f v (A.center s) (cut + (j : ℤ) * N) legal) :
    ∃ n : ℕ, b = cut + (n : ℤ) * N ∧ AgreesOn f v (A.center s) b := by
  obtain ⟨n, he, hBlocks⟩ := DeepPads.atBlocks_of_star hCut hPad
  have hPos : 0 < (N : ℤ) := by
    have hd := A.searches.d_ge
    have hAdjust := A.adjustMin
    have hAdjust' : 0 < A.adjustLength := (pow_pos (by omega : 0 < A.searches.d) 2).trans_le hAdjust
    omega
  have hAt (j : ℕ) (hj : j ≤ n) :
      AgreesOn f v (A.center s) (cut + (j : ℤ) * N) := by
    induction j with
    | zero => simpa using hSender
    | succ j ih =>
      have hRec := ih (Nat.le_of_succ_le hj)
      have hj' : j < n := Nat.lt_of_succ_le hj
      have hΔ : cut + ((j + 1 : ℕ) : ℤ) * N - (cut + (j : ℤ) * N) = N := by push_cast; ring
      obtain ⟨u, hp, hLegal, hAg⟩ := (DeepPads.mem_padding_piece hCov hΔ).mp (hBlocks j hj')
      have hb : cut + (j : ℤ) * N < b := by
        rw [he]
        have hJ : (j : ℤ) < (n : ℤ) := by exact_mod_cast hj'
        simpa only [add_comm cut] using add_lt_add_left (mul_lt_mul_of_pos_right hJ hPos) cut
      have hSeen : AgreesOn f u (cut + (j : ℤ) * N)
          (cut + (j : ℤ) * N + 2 * (A.adjustLength : ℤ)) := by
        intro k hk hk'
        apply hAg k hk
        have hEq : ((j + 1 : ℕ) : ℤ) * N = (j : ℤ) * N + N := by push_cast; ring
        omega
      have hu := hJoin j hb hRec u hp hLegal hSeen
      subst u
      intro z hz hz'
      by_cases hl : z < cut + (j : ℤ) * N
      · exact hRec z hz hl
      · exact hAg z (le_of_not_gt hl) hz'
  exact ⟨n, he, by rw [he]; exact hAt n le_rfl⟩

theorem receiving_rotation {P : Positions ι} {C : Scales} {J : Finset ι} {early : Finset ℤ}
    {K : ℤ} {shift : ι → ℤ} {legal : (ℤ → α) → ℤ → Prop} {next : ℤ → Prop}
    {cut stop : ℤ} {mode : Bool} {i : ι} {kind : Kind}
    (R : Read A P C J early K shift legal next f u cut e mode i kind stop)
    (hLarge : 2 * (A.adjustLength : ℤ) ≤ C.G)
    (hPure : AgreesOn f v (A.center s) cut)
    (hMatch : NextMatches A f v (A.center s) cut legal) :
    u = v :=
  hMatch hPure u R.period R.legal_phase
    (fun z hz hz' => R.continuation z hz (by omega))

theorem read_disagreement_present {P : Positions ι} {C : Scales} {J : Finset ι} {early : Finset ℤ}
    {K : ℤ} {shift : ι → ℤ} {legal : (ℤ → α) → ℤ → Prop} {next : ℤ → Prop}
    {cut stop : ℤ} {mode : Bool} {i : ι} {kind : Kind}
    (R : Read A P C J early K shift legal next f v cut e mode i kind stop)
    (hFirst : MarkerSearch.FirstAfter {x | f x ≠ v x} cut q)
    (hFoundAtEnd : mode = true → q < e) :
    (observe A f v cut e K).mismatch = some q := by
  have hm : (observe A f v cut e K).mismatch =
      if q < e then some q else none := first_mismatch_from_disagreement hFirst
  by_cases hq : q < e
  · rwa [ite_eq_left hq] at hm
  · have hNone : (observe A f v cut e K).mismatch = none := by rwa [ite_eq_right hq] at hm
    have hStop := R.stopped
    rw [hNone] at hStop
    cases hStop
    exact (hq (hFoundAtEnd (R.actual_end rfl))).elim

theorem true_adjusted_anchor_in_observation {K cut : ℤ}
    (hq : (observe A f v cut e K).mismatch = some q)
    (hBound : 0 ≤ A.adjustedAnchor f v q - q ∧ A.adjustedAnchor f v q - q ≤ K) :
    A.adjustedAnchor f v q ∈ (observe A f v cut e K).anchors := by
  simp only [observe] at hq ⊢
  rw [hq, Option.getD_some]
  split
  · exact Finset.mem_singleton_self _
  · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

end StarHeight.DeepPhysical
