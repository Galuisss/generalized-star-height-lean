module

public import StarHeight.StandardState

/-! Only the initial head of a continuing run can supply a nonzero
delayed term at the final disagreement. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program

open OAI.GeneralizedStarHeight LocalMarkers WordIntervals
open EpisodeTerminal EpisodeTerminal.Parameters EarlyState EarlyEnds
open DeepStop DeepHead DeepTracking DeepCross DeepGridTrajectory
open scoped Classical

variable {α W M : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N : ℕ}
  (P : Program α W M g K r d N)
  {f v : ℤ → α} {s z t e q a : ℤ} {legal Δ mid}

structure GridWindows : Prop where
  size : 100*P.E.scale.width ≤ P.E.scale.restartLength
  gap : ∀ δ ∈ P.Δ, δ ≤ P.I
  zero : 0 ∈ P.Δ
  center : ∀ t, t ≤ P.E.center t ∧ P.E.center t ≤ t + P.E.scale.restartLength - 20*P.E.scale.width
  periodic : ∀ v : ℤ → α, ShortPeriod P.E.searches.d v → Function.Periodic v (N:ℤ)
  head : ∀ f v t, ShortPeriod P.E.searches.d v → P.E.normalize v t = t →
    AgreesOn f v t (t+P.E.scale.restartLength-20*P.E.scale.width) → StandardHead P.E f v t

theorem standard_post_zero (G : P.GridWindows)
    (T : StandardHead P.E f v z)
    (ha : AgreesOn f v z (P.E.center z)) (e t : ℤ)
    (records : ℤ → Memory M g K r) : P.post f e records z t = 0 := by
  by_cases h : ∃ q, P.targets f e z t q
  · obtain ⟨q,h⟩ := h
    rw [P.post_eq h]
    obtain ⟨_,v',hv',hm,⟨j,hj,hgrid⟩,hl,hu⟩ := h
    obtain rfl := Option.some.inj (T.seed.symm.trans hv')
    have hb : P.E.headBase f z = z := by simp [headBase,T.no_marker,T.seed,T.normalized]
    rw [T.normalized] at hgrid
    let a := t-z
    have he : a = (j:ℤ)*N := by unfold a;omega
    have ha₀ : 0 ≤ a := he.symm ▸ (by positivity : 0 ≤ (j:ℤ)*N)
    have hv := (P.E.seed_spec.mp T.seed).1
    have hp : Function.Periodic v a := he.symm ▸ (G.periodic v hv).nat_mul j
    have hB : P.E.Bounds := P.geometry.bounds
    have hmin := (DeepActual.upper_ge_minimum hB _).trans hl
    have hq := (mismatch_found hm).1
    let f' := advanced f q a
    have hrel : q-a-z = q-t := by unfold a;ring
    have hbound : z+P.E.scale.restartLength-20*P.E.scale.width ≤ q-a := by omega
    have hc := (G.center z).2
    have hq' : MarkerSearch.FirstAfter {i | f' i ≠ v i} (P.E.center z) (q-a) := by
      have hqv := hp (q-a)
      rw [sub_add_cancel] at hqv
      refine ⟨?_,by omega,?_⟩
      · change advanced f q a (q-a) ≠ v (q-a)
        rw [advanced,ite_eq_right (by omega),sub_add_cancel,← hqv]
        exact hq.1
      · intro i hi hi'
        by_contra! h
        change advanced f q a i ≠ v i at hi
        rw [advanced,ite_eq_left h] at hi
        have := hq.2.2 i hi hi'
        omega
    have hpre : AgreesOn f' v z (q-a) := by
      intro i hi hi'
      rcases lt_or_ge i (P.E.center z) with hz|hz
      · exact (ite_eq_left hi').trans (ha i hi hz)
      exact agrees_before_first hq' i hz hi'
    have hs := G.head f' v z hv T.normalized (fun i hi hi' =>
      hpre i hi (hi'.trans_le hbound))
    have hh := P.late_restart hs.no_marker hs.seed hq' (by rwa [T.normalized,hrel])
    rw [hb]
    exact P.standard_reject_pair hs hq' G.size (by rwa [hrel]) G.gap hpre hh _
  rw [post,dite_eq_right h]

theorem grid_delivery (G : P.GridWindows)
    (S : Sender P.E f v legal Δ P.I s a (P.contactOrigin f s) mid)
    (hs : P.run.Reach f s) (hc : P.clear f e s)
    (n : ℕ) (hn : 0 < n) (ht : t = P.pivot f v s+(n:ℤ)*P.E.scale.restartLength)
    (hpure : AgreesOn f v (P.E.center s) t)
    (hStd : ∀ j : ℕ, 0 < j → j < n →
      StandardHead P.E f v (P.pivot f v s+(j:ℤ)*P.E.scale.restartLength)) :
    Delayed.sum P.E f (P.post f e (P.run.record f)) t = P.post f e (P.run.record f) s t := by
  have hB : P.E.Bounds := P.geometry.bounds
  have hπ := hB.width_pos
  have hN : P.E.scale.restartLength = N := P.length
  have hbase : s-5*P.E.scale.width ≤ P.pivot f v s := (sender_base_range hB S).1
  have hlen := G.size
  have hge (j : ℕ) (hj : 0 < j) : P.E.center s ≤
      P.pivot f v s + (j:ℤ)*P.E.scale.restartLength := by
    have hh := (G.center s).2
    have hn' : P.E.scale.restartLength ≤ (j:ℤ)*P.E.scale.restartLength := by
      rw [hN];exact_mod_cast Nat.le_mul_of_pos_left _ hj
    omega
  have hst : s < t := by
    have h₀ : P.E.scale.restartLength ≤ (n:ℤ)*P.E.scale.restartLength := by
      rw [hN];exact_mod_cast Nat.le_mul_of_pos_left _ hn
    omega
  apply P.deep_delivered hs hst hc
  intro z hz hsz hzt
  subst t
  obtain ⟨_,he⟩ := phased_before_grid hB S P.long n hn hpure hStd hs z hz hsz.le hzt
  rcases he with rfl|⟨j,hj,hz',_⟩
  · omega
  change z = P.pivot f v s+(j:ℤ)*P.E.scale.restartLength at hz'
  have hjn : j < n := by
    by_contra! he
    have := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr he) (by omega : 0 ≤ P.E.scale.restartLength)
    omega
  subst z
  apply P.standard_post_zero G (hStd _ hj hjn)
  intro i hi hi'
  apply hpure i ((hge j hj).trans hi)
  have hgap := mul_le_mul_of_nonneg_right (show (j:ℤ)+1 ≤ n by omega) (by omega : 0 ≤ P.E.scale.restartLength)
  rw [add_mul,one_mul] at hgap
  have := (G.center (P.pivot f v s+(j:ℤ)*P.E.scale.restartLength)).2
  omega

end StarHeight.EarlyPlan.Program
