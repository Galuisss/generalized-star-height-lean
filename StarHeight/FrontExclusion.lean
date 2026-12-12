module

public import StarHeight.FrontChain

/-! No large block occurs in a completed early transmission. A proposed
deep receiver is excluded both before and after normalization. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program.FrontLaw
open OAI.GeneralizedStarHeight LocalMarkers WordIntervals
open EpisodeTerminal DeepTracking DeepCross DeepHead FrontVeto DeepStop DeepPads DeepFilter DeepReceiver
open scoped Classical Computability

variable {α W M ι : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N : ℕ}
  {P : Program α W M g K r d N} {legal allow} {G D n : ℤ}
  (H : P.FrontLaw legal allow G D n)
  {f v u : ℤ → α} {s t k l p z b e : ℤ}

include H

theorem standard_after (hv : ShortPeriod P.E.searches.d v) {j : ℕ} (hj : 0 < j)
    (h : AgreesOn f v (P.E.center s) (P.E.normalize v s + (j:ℤ)*P.E.scale.restartLength+G)) :
    StandardHead P.E f v (P.E.normalize v s + (j:ℤ)*P.E.scale.restartLength) := by
  have hj' : P.E.scale.restartLength ≤ (j:ℤ)*P.E.scale.restartLength := by
    rw [show P.E.scale.restartLength = N from P.length]
    exact_mod_cast Nat.le_mul_of_pos_left _ hj
  have hc := (H.arithmetic.center s).2
  have hB := H.arithmetic.bounds
  have hs := H.short
  unfold EpisodeEndpoint.Scale.stop at hs
  have hn := (hB.normalization v s).1
  have hu := hB.bound_le_width
  have hπ := hB.width_pos
  have hh := H.headBound
  exact H.full f v _ hv (H.increment (H.normalized v hv s) hv j)
    (fun i hi hi' => h i (by omega) (by omega))

theorem early_only_small (hword : P.run.Reach f e) (hs : P.run.Reach f s)
    (hp : p ∈ P.S.positions) (hkl : s+p ≤ l) (hl : l ≤ e)
    (hpad : piece f (s+p) l ∈ (padding P.E.searches.d N legal)∗)
    (hq : allow f l b) : P.SmallChain f s (s+p) l := by
  obtain ⟨j,rfl,hblocks⟩ := atBlocks_of_star hkl hpad
  rcases H.trace hword hs hp j hblocks hl with ⟨_,h⟩|⟨v,t,ht,_⟩
  · exact h
  have hte : t < e := by have := ht.lower;have := H.span;omega
  have hskip := Boundaries.next_skipped H.arithmetic.bounds H.arithmetic.length hword ht.reach hte
  exact (H.rejects_early ht hskip hq).elim

variable {m K' stop : ℤ} {J : Finset ι} {δ : ι → ℤ}
  {nextSender : ℤ → Prop} {mode : Bool} {i : ι} {kind : Kind} {P' : Positions ι}

theorem blocks_exclude_deep (hword : P.run.Reach f e) (hs : P.run.Reach f s)
    (hp : p ∈ P.S.positions) (hkl : s+p ≤ l)
    (hpad : piece f (s+p) l ∈ (padding P.E.searches.d N legal)∗)
    (hK : K' = H.extra) (hEnd : m ≤ e) (hMode : mode = true → m = e)
    (R : Read P.E P' ⟨P.E.scale.restartLength,P.E.scale.stride,G,D,P.E.lag⟩
      J P.S.positions K' δ legal nextSender f v l m mode i kind stop) : False := by
  subst K'
  have hvis : l+G ≤ m := R.visible
  have hB := H.arithmetic.bounds
  have hπ := hB.width_pos
  have hG := H.arithmetic.room
  have hl : l < e := by omega
  have hK : 0 ≤ H.extra := (H.adjust f v l).1.trans (H.adjust f v l).2
  have hN : P.E.scale.restartLength = N := P.length
  have hpos := (H.offset p hp).1
  obtain ⟨j,hj,hblocks⟩ := atBlocks_of_star hkl hpad
  have htrail := H.trace hword hs hp j hblocks (hj ▸ hl.le)
  unfold Trail at htrail
  rw [←hj] at htrail
  rcases htrail with ⟨hb,_⟩|⟨w,t,ht,_⟩
  · let z := s+(j:ℤ)*N
    have heq : l = z+p := by unfold z;omega
    have hz : P.run.Reach f z := hb
    have hze : z < e := by omega
    have hhead := H.head f v z p hp R.period (heq ▸ R.legal_phase) (heq ▸ R.continuation)
    have hshift := hB.normalization v z
    have hfit := (H.arithmetic.center z).2
    have hu := H.arithmetic.normalize v z
    have hcenter := H.ordinary z
    have hi := (H.offset p hp).2
    apply FrontVeto.rejects H.arithmetic hhead hp (k := l) (abs_le.mpr ⟨by omega,by omega⟩)
      _ (Boundaries.drop_prefix hB H.arithmetic.length hword hz hze.le) hze
      (fun i hi hi' => by omega) (by omega) H.short
      (fun j hj h => H.standard_after R.period hj h) hK (H.adjust f v) hEnd hMode R
    rw [show l-p-P.E.normalize v z = -(P.E.normalize v z-z) by omega]
    exact dvd_neg.mpr hu
  · have hte : t < e := by have := ht.lower;have := H.span;omega
    have hskip := Boundaries.next_skipped hB H.arithmetic.length hword ht.reach hte
    have hmatch := H.large_match ht hskip R.period R.legal_phase (fun z hz hz' =>
      R.continuation z hz (hz'.trans_le (add_le_add_right H.room l)))
    subst w
    have hstart : Start P.E f v t := ⟨ht.standard.no_marker,ht.standard.no_anchor,
      ht.standard.seed,ht.standard.good,ht.standard.no_contact⟩
    have hm := ht.moved
    have hc : P.E.center t ≤ l+G := by have := ht.before;omega
    apply FrontVeto.rejects H.arithmetic hstart hp (k := l) _ _
      (Boundaries.drop_prefix hB H.arithmetic.length hword ht.reach hte.le) hte ht.pure hc
      H.short (fun j hj h => H.standard_after R.period hj h) hK (H.adjust f v) hEnd hMode R
    · rw [ht.standard.normalized,abs_of_nonneg hm.1]
      exact hm.2
    · rw [ht.standard.normalized]
      exact ht.clock

end StarHeight.EarlyPlan.Program.FrontLaw
