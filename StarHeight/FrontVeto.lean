module

public import StarHeight.DeepPhysical

/-! A deep decoder seen after an early offset triggers the early veto.
The first normalized base can be shifted from the origin. On the subsequent
grid every complete head is standard. -/

@[expose] public section
namespace StarHeight.FrontVeto
open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeDeep EpisodeTerminal EpisodeTerminal.Parameters DeepHead DeepTracking
open DeepCross DeepKeepGrid DeepStop DeepFilter DeepExclusion DeepReceiver

variable {α V ι : Type*} [AddCommGroup V]
  {A : Parameters α V} {f v : ℤ → α} {s q k e G D n U : ℤ} {early : Finset ℤ}

private def zeroIndex : Positions Unit :=
  ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => .plain,fun _ => false⟩

/-- The grid proof needs only a continuing terminal seed. A zero offset
makes its retention predicate exactly the test at the normalized base. -/
structure Start (A : Parameters α V) (f v : ℤ → α) (s : ℤ) : Prop where
  no_marker : A.η f s = none
  no_anchor : A.ζ f s = none
  seed : A.seed f (A.center s) = some v
  head : ¬A.headFault f s
  no_contact : A.contactBase f s = none

theorem Start.sender (B : A.Bounds) (H : Start A f v s) (h : s ≤ A.center s) :
    Sender A f v (fun _ _ => True) ∅ 0 s 0 none false := by
  refine ⟨H.no_marker,H.head,H.seed,H.no_contact,by simp,by simp,?_,trivial,by simp⟩
  intro i hi hi'
  change i < A.normalize v s + 0 at hi'
  have := (B.normalization v s).2
  omega

structure Arithmetic (A : Parameters α V) (G D n U : ℤ) : Prop where
  bounds : A.Bounds
  length : 11*A.scale.width < A.scale.restartLength
  room : 21*A.scale.width ≤ G
  stride : A.scale.stride ∣ A.scale.width
  divides : A.scale.width ∣ A.scale.restartLength
  clock : A.clock n = 0
  period : A.clock A.scale.restartLength = 0
  normalize : ∀ v s, n ∣ A.normalize v s - s
  gap : A.span + A.normalizationBound + U ≤ D
  shift : 0 ≤ U
  fit : U ≤ G
  center : ∀ s, s ≤ A.center s ∧ A.center s - s ≤ G

theorem mismatch_veto (B : Arithmetic A G D n U) (H : Start A f v s)
    {p : ℤ} (hp : p ∈ early) (hShift : |k-p-A.normalize v s| ≤ U)
    (hDiv : n ∣ k-p-A.normalize v s)
    (hWhole : Boundaries A f s e) (hse : s < e)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q) (hqe : q < e)
    (hStd : ∀ j : ℕ, 0 < j → A.normalize v s+(j:ℤ)*A.scale.restartLength+G ≤ q →
      StandardHead A f v (A.normalize v s+(j:ℤ)*A.scale.restartLength))
    {O : Observation} (hO : O.position = q) (ha : A.adjustedAnchor f v q ∈ O.anchors) :
    EarlyVeto ⟨A.scale.restartLength,A.scale.stride,G,D,A.lag⟩ A.clock A.badClock early k O := by
  have hS := H.sender B.bounds (B.center s).1
  have hπ := B.bounds.width_pos
  have h₀ : A.normalize v s - A.normalize v s ≤ A.scale.width := by omega
  have hc : CloseMod A.scale.stride 0 (A.normalize v s - A.normalize v s) := ⟨0,by simp⟩
  have hle : A.normalize v s ≤ q := (B.bounds.normalization _ _).2.trans
    ((B.center s).1.trans hq.2.1)
  have hret := grid_retains_index (A := A) (s := s) (origin := s) (f := f) (v := v)
    (I := 0) (n := n) (bound := 0) (q := q) (e := e) (contact := none) (middle := false)
    (O := O) (Δ := ∅) (legal := fun _ _ => True) B.bounds zeroIndex () G (A.span+A.normalizationBound) hS
    B.length B.room h₀ rfl B.clock (B.normalize v) B.divides B.stride B.period hc
    (by omega) le_rfl (by simp) hWhole .start hse hq hle hqe (B.center s).2 hStd hO ha
  obtain ⟨z,hz,hret⟩ := hret
  refine deep_veto_from_early (D₀ := A.span+A.normalizationBound) hp hz hShift B.fit B.gap
    B.clock hDiv ?_
  simpa [Retained,zeroIndex] using hret

theorem end_veto (B : Arithmetic A G D n U) {O : Observation} {p : ℤ}
    (hp : p ∈ early) (hShift : |k-p-A.normalize v s| ≤ U)
    (hDiv : n ∣ k-p-A.normalize v s)
    (hGrid : ∃ j : ℕ, 0 < j ∧ e = A.normalize v s+(j:ℤ)*A.scale.restartLength)
    (hO : O.position = e) (ha : e ∈ O.anchors) :
    EarlyVeto ⟨A.scale.restartLength,A.scale.stride,G,D,A.lag⟩ A.clock A.badClock early k O := by
  obtain ⟨j,_,hj⟩ := hGrid
  refine deep_veto_from_early hp ha hShift B.fit B.gap B.clock hDiv (.inl ⟨j,?_⟩)
  change |O.position - A.normalize v s - (j:ℤ)*A.scale.restartLength| ≤ G
  rw [hO,hj,add_sub_cancel_left,sub_self,abs_zero]
  exact B.shift.trans B.fit

theorem rejects (B : Arithmetic A G D n U) (H : Start A f v s)
    {p : ℤ} (hp : p ∈ early) (hShift : |k-p-A.normalize v s| ≤ U)
    (hDiv : n ∣ k-p-A.normalize v s) (hWhole : Boundaries A f s e) (hse : s < e)
    (hPure : AgreesOn f v (A.center s) k) (hCenter : A.center s ≤ k+G)
    (hFit : G ≤ A.scale.stop)
    (hStd : ∀ j : ℕ, 0 < j →
      AgreesOn f v (A.center s) (A.normalize v s+(j:ℤ)*A.scale.restartLength+G) →
      StandardHead A f v (A.normalize v s+(j:ℤ)*A.scale.restartLength))
    {m K stop : ℤ} {P : Positions ι} {J : Finset ι} {δ : ι → ℤ}
    {legal : (ℤ → α) → ℤ → Prop} {next : ℤ → Prop} {mode : Bool} {i : ι} {kind : Kind}
    (hK : 0 ≤ K) (hAdj : ∀ q, 0 ≤ A.adjustedAnchor f v q - q ∧ A.adjustedAnchor f v q - q ≤ K)
    (hEnd : m ≤ e) (hMode : mode = true → m = e)
    (R : Read A P ⟨A.scale.restartLength,A.scale.stride,G,D,A.lag⟩ J early K δ
      legal next f v k m mode i kind stop) : False := by
  apply R.index.2.2.2
  cases hq : (observe A f v k m K).mismatch with
  | some q =>
    have hm : mismatch f v k m = some q := hq
    obtain ⟨hfirst,hqe⟩ := mismatch_found hm
    have hafter : k+G ≤ q := by
      by_contra! h
      exact hfirst.1 (R.continuation q hfirst.2.1 h)
    have hpure : AgreesOn f v (A.center s) q := by
      intro z hz hz'
      rcases lt_or_ge z k with h|h
      · exact hPure _ hz h
      exact agrees_before_first hfirst _ h hz'
    have hf : MarkerSearch.FirstAfter {x | f x ≠ v x} (A.center s) q :=
      ⟨hfirst.1,hCenter.trans hafter,fun z hz hz' => le_of_not_gt (fun h => hz (hpure z hz' h))⟩
    exact mismatch_veto B H hp hShift hDiv hWhole hse hf (hqe.trans_le hEnd)
      (fun j hj he => hStd j hj (fun z hz hz' => hpure z hz (hz'.trans_le he)))
      (by rw [Observation.position,hq];rfl) (DeepPhysical.true_adjusted_anchor_in_observation hq (hAdj q))
  | none =>
    have hn := R.stopped
    rw [hq] at hn
    have hkind : kind = .noDisagreement := by cases hn;rfl
    obtain rfl := hMode (R.actual_end hkind)
    have hm : mismatch f v k m = none := hq
    have hpure : AgreesOn f v (A.center s) m := by
      intro z hz hz'
      rcases lt_or_ge z k with h|h
      · exact hPure _ hz h
      exact first_mismatch_before hm z h hz'
    have hend := grid_at_wordEnd_horizon B.bounds (H.sender B.bounds (B.center s).1)
      B.length hWhole hse hpure (by
        intro j hj hle
        apply hStd j hj
        change A.normalize v s + (j:ℤ)*A.scale.restartLength+A.scale.stop ≤ m at hle
        exact fun z hz hz' => hpure _ hz (by omega))
    apply end_veto B hp hShift hDiv hend
    · rw [Observation.position,hq];rfl
    · have hpos : 0 < A.adjustLength := by
        have := A.searches.d_ge
        have := A.adjustMin
        nlinarith
      simp [observe,hm,show ¬m+A.adjustLength ≤ m by omega,hK]

end StarHeight.FrontVeto
