module

public import StarHeight.EpisodeEarlyLoss
public import StarHeight.ParamsOuterFault

@[expose] public section

open OAI.GeneralizedStarHeight LocalMarkers
open StarHeight EpisodeOuter EpisodeTerminal EpisodeCompetition EarlyPlan
open scoped Classical

namespace StarHeight.EpisodeOuter

variable {α : Type*} {g B d : ℕ}

private theorem pure_rule_empty {v : ℤ → α} (hv : DeepCross.ShortPeriod d v)
    {c K : ℕ} (R : Rule α c K) (hd : d ≤ c) : R.markers v = ∅ := by
  obtain ⟨p,hp,hp',hper⟩ := hv
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro q hq
  have hpstep : (fun i => v (i+(p:ℤ))) = v := funext hper
  have hq' : q+(p:ℤ) ∈ R.markers v := (R.translate v p q).mp (hpstep.symm ▸ hq)
  have h := R.separated v q hq (q+p) hq' (by omega)
  have ha : |q-(q+(p:ℤ))| = p := by
    rw [show q-(q+(p:ℤ))=-(p:ℤ) by ring]
    simp
  omega

theorem Sources.pure_local_fault_absent (S : Sources α g B) (hB : (0:ℤ)<B)
    (hSlope : 0 ≤ S.references.rightSlope) {v : ℤ → α} (hv : DeepCross.ShortPeriod d v)
    (hdL : d ≤ S.references.leftSource.d) (hdR : d ≤ S.references.rightSource.d) (t : ℤ) :
    ¬ EpisodeLocal.Fault (S.references.references v) (fun j => (S.ordinary j).window v) (S.extra.window v) B t := by
  let R := S.references.references v
  have hME : R.rightMarkers = ∅ := pure_rule_empty hv S.references.rightSource.rule hdR
  have hML : R.leftMarkers = ∅ := pure_rule_empty hv S.references.leftSource.rule hdL
  have hLeft (a) : R.left a = none := MarkerSearch.search_none.mpr (fun x hx => by rw [hML] at hx; exact hx.elim)
  have hRight (a) : R.right B a = none := (EndSearch.search_none hB hSlope).mpr
    (fun x hx => by have he := hx.1; rw [hME] at he; exact he.elim)
  have hUn : ¬ R.Unstable B t := by
    rintro ⟨a,_,_,h⟩
    have he := (hRight t).trans ((hRight (t+a)).symm)
    unfold EpisodeLocal.References.right at he
    rw [add_right_comm t a R.rightCenter] at he
    exact h he
  have hRef : R.select B t = none := by simp [EpisodeLocal.References.select,hLeft,hRight]
  rintro (h | ⟨m,hm,_⟩)
  · exact hUn h
  · rw [hRef] at hm
    cases hm

end StarHeight.EpisodeOuter

namespace StarHeight.EarlyPlan.Program

open Params EarlyState

variable {α M W : Type*} [Fintype α] [Monoid M] [Fintype M] [AddCommGroup W]
  {g K r d N j : ℕ} (P : Program α W M g K r d N)

/-- Small continuations have no head fault throughout the full inspection window. -/
theorem small_head_of_placement (O : PlacedOuter α j)
    (hLocal : ∀ f t, P.E.localFault f t ↔ O.localFault f t)
    (hL : d ≤ O.sources.references.leftSource.d) (hR : d ≤ O.sources.references.rightSource.d)
    (hTerm : d ≤ P.E.searches.d) (hSpan : 0 ≤ P.E.span) (head : ℤ)
    (hWin : ∀ s a, |a| ≤ P.E.span → P.E.searches.Visible (s+P.I) (s+head) (P.E.center s+a))
    (hLeft : P.I ≤ P.E.lag) (hRight : P.E.lag+O.lastOffset ≤ head)
    (f v : ℤ → α) (s : ℤ) (hv : DeepCross.ShortPeriod d v) (he : AgreesOn f v (s+P.I) (s+head)) :
    ¬ P.E.headFault f s ∧ P.E.η f s = none ∧ P.E.seed f (P.E.center s) = some v := by
  have hB : (0:ℤ) < O.placement.scales.B := by exact_mod_cast O.placement.scales.B_pos
  have ht : ¬ O.localFault v (s+P.E.lag) := O.sources.pure_local_fault_absent hB
    O.referenceBands.slope_nonneg hv hL hR _
  have hFalse : ¬ P.E.localFault f (s+P.E.lag) := fun h => ht ((O.localFault_congr (by omega) (by omega) he).mp
    ((hLocal f _).mp h))
  have hv' : DeepCross.ShortPeriod P.E.searches.d v := by
    obtain ⟨p,hp,hp',hP⟩ := hv
    exact ⟨p,hp,hp'.trans_le hTerm,hP⟩
  have hVis := hWin s 0 (by simpa using hSpan)
  rw [add_zero] at hVis
  refine ⟨DeepPure.pure_head_no_fault hv' hSpan (hWin s) he hFalse,
    (DeepPure.physical_terminal_returns hv' hVis he).1,?_⟩
  exact P.E.seed_spec.mpr ⟨hv', fun i hi hi' => he i (hVis.2.2.1.trans hi) (hi'.trans_le hVis.2.2.2)⟩

variable {index : Label M g K → Fin g} (A : EarlyScales P.S.C g (Fintype.card M) index)

/-- The preliminary menu rejects at most one offset among copies of the
same certificate, since their interval translation is the same. -/
theorem preliminary_same_key (hIndex : ∀ a, index a = a.2.1.j)
    (hMove : P.S.move = Compact.translate index A.width)
    (f : ℤ → α) (s : ℤ) (a : Key M g) (Q : Finset ℤ) (hQ : ∀ p ∈ Q, P.S.hasKey a p) :
    (Q.filter (fun p => A.rejects f (s+p))).card ≤ 1 := by
  apply A.rejects_sparse f s Q
  intro p hp q hq
  have identify (p : ℤ) (h : P.S.hasKey a p) : ∃ i : Slot M g K r, P.S.position i = p ∧ i.1.2.1.j = a.j := by
    obtain ⟨hp,ha⟩ := h
    obtain ⟨i,hi⟩ := Set.mem_toFinset.mp hp
    change P.S.position i = p at hi
    subst p
    have hlabel := P.S.label_pos i
    rw [hlabel] at ha
    exact ⟨i,rfl,congrArg OAI.GeneralizedStarHeight.SplitMetadata.Kind.j ha⟩
  obtain ⟨i,hi,hj⟩ := identify p (hQ p hp)
  obtain ⟨i',hi',hj'⟩ := identify q (hQ q hq)
  rw [←hi,←hi',Scheme.position,Scheme.position,hMove,Compact.place,Compact.place,Compact.translate,Compact.translate,hIndex,hIndex,hj,hj']
  exact abs_le.mpr ⟨by linarith [P.S.C.pos i,P.S.C.bound i'],by linarith [P.S.C.pos i',P.S.C.bound i]⟩

end StarHeight.EarlyPlan.Program
