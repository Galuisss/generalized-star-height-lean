module

public import StarHeight.EpisodeEarlyLocality

@[expose] public section

namespace StarHeight.EarlyState

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers RightRegular
open EpisodeOuter EpisodeTerminal
open scoped Classical

variable {α M W : Type*} [Monoid M] [Fintype M] [AddCommGroup W] {g B : ℕ} [NeZero g]
  {S : Sources α g B} {T : FreeMonoid α →* M} {E : Parameters α W}
  {C : ClockTests (Tag M g B) W} {β : (Fin g → Entry M) → V M}

omit [NeZero g] in
private theorem predict_template (A : Plan α M g B) (f v : ℤ → α) (s : ℤ)
    (hv : E.adjustmentSeed f (s+A.earlyEnd) = some v) :
    A.predict T E f s = A.predictedFrom T E ⟨v,(E.adjustmentSeed_spec.mp hv).1⟩ s := by
  let w : Params.ShortStream α E.searches.d := ⟨v,(E.adjustmentSeed_spec.mp hv).1⟩
  have ex : ∃ u : Params.ShortStream α E.searches.d,
      E.adjustmentSeed f (s+A.earlyEnd) = some u.val := ⟨w,hv⟩
  have he : ex.choose = w := Subtype.ext (Option.some.inj (ex.choose_spec.symm.trans hv))
  rw [Plan.predict,dite_eq_left ex,he]

/-- The prediction reads the actual template over all outer anchor intervals. -/
theorem pure_prediction_diagonal {f v : ℤ → α} {s d : ℤ} (hB : 0 < B)
    (hV : S.SuffixWindows E s (s+S.earlyEnd) d) (hOrder : S.AnchorOrder s d)
    (he : AgreesOn f v (s+S.earlyEnd) d) (hShort : DeepCross.ShortPeriod E.searches.d v)
    (hβ : ∀ x, β (predictedCell x x) = 0) : diagonal (S.plan T E) T β f s d = 0 := by
  let A := S.plan T E
  have hSeed : E.adjustmentSeed f (s+A.earlyEnd) = some v := E.adjustmentSeed_spec.mpr
    ⟨hShort,fun i hi hi' => he i hi (hi'.trans_le hV.early.2)⟩
  have hP := predict_template (T := T) S.raw f v s hSeed
  obtain ⟨_,_,ha⟩ := S.suffix_reads T E hB hV he
  change diagonal A T β f s d = 0
  unfold diagonal
  cases hA : A.mainAnchors f s with
  | none => rfl
  | some a =>
    have haV : A.mainAnchors v s = some a := ha ▸ hA
    obtain ⟨ho,h0,h1⟩ := S.anchors_order T E hB hOrder a hA
    have hreads (i : Fin g) : product T v (a i.castSucc) (a i.succ) = product T f (a i.castSucc) (a i.succ) := by
      symm
      exact product_congr_in_bounds T he (h0.trans (ho (Fin.zero_le _))) ((ho (Fin.le_last _)).trans h1)
    have hPred : A.prediction f s = fun i => product T f (a i.castSucc) (a i.succ) := by
      change (S.raw.predict T E f s).entries = _
      rw [hP]
      have hRaw : (S.raw (M := M)).mainAnchors v s = some a := haV
      simp only [Plan.predictedFrom,hRaw,Option.elim_some,hreads]
    simp only [Plan.products,hPred,hβ,map_zero]

omit [NeZero g] in
/-- The backward patch supplies the part omitted by normalizing the origin. -/
theorem backward_pure {f v : ℤ → α} {s : ℤ}
    (hv : E.adjustmentSeed f (s+S.earlyEnd) = some v) :
    (S.plan T E).backward f s = product T v (E.normalize v s+S.earlyEnd) (s+S.earlyEnd) := by
  change (S.raw.predict T E f s).backward = _
  rw [predict_template (T := T) S.raw f v s hv]
  change product T v (s+S.earlyEnd-(s-E.normalize v s)) (s+S.earlyEnd) = _
  congr 1
  ring

set_option maxHeartbeats 750000 in
/-- For a middle episode the outer translation agrees with the translation
of its completion at the normalized phase, through the common endpoint. -/
theorem middle_completed_sigma {f v : ℤ → α} {s q b : ℤ}
    (hB : 0 < B) (hShort : DeepCross.ShortPeriod E.searches.d v)
    (he : AgreesOn f v (s+S.earlyEnd) q) (hBase : E.normalize v s ≤ s)
    (hStd : E.normalize v (E.normalize v s) = E.normalize v s)
    (hClock : E.clock (E.normalize v s-s) = 0)
    (hActual : (E.evaluate f s).regular = true ∧ (E.evaluate f s).ending = b ∧
      (E.evaluate f s).anchor = E.adjustedAnchor f v q)
    (hCompleted : (E.evaluate (complete f v q) (E.normalize v s)).regular = true ∧
      (E.evaluate (complete f v q) (E.normalize v s)).ending = b ∧
      (E.evaluate (complete f v q) (E.normalize v s)).anchor = E.adjustedAnchor (complete f v q) v q)
    (hRead : S.SuffixWindows E s (s+S.earlyEnd) (b-tailWidth E))
    (hRead' : S.SuffixWindows E (E.normalize v s) (E.normalize v s+S.earlyEnd) (b-tailWidth E))
    (hOrder : S.AnchorOrder s (b-tailWidth E)) (hOrder' : S.AnchorOrder (E.normalize v s) (b-tailWidth E))
    (hD : b-tailWidth E ≤ q) (hβ : ∀ x, β (predictedCell x x) = 0) :
    sigma (S.plan T E) T E C β f s (E.normalize v s+40*E.scale.width) =
      completedCorrection (S.plan T E) T E C β f v (E.normalize v s) q := by
  let A := S.plan T E
  let s' := E.normalize v s
  let d := b-tailWidth E
  let u := s'+40*E.scale.width
  let f' := complete f v q
  have hPre : AgreesOn f v (s+S.earlyEnd) d := fun i hi hi' => he i hi (hi'.trans_le hD)
  have hPre' : AgreesOn f' v (s'+S.earlyEnd) d := fun i _ hi => complete_before f v (hi.trans_le hD)
  have hSd : s+S.earlyEnd ≤ d := by have := hRead.early.2; omega
  have hPatch : A.backward f s * product T f (s+A.earlyEnd) d =
      A.backward f' s' * product T f' (s'+A.earlyEnd) d := by
    have hSeed : E.adjustmentSeed f (s+S.earlyEnd) = some v := E.adjustmentSeed_spec.mpr
      ⟨hShort,fun i hi hi' => hPre i hi (hi'.trans_le hRead.early.2)⟩
    have hSeed' : E.adjustmentSeed f' (s'+S.earlyEnd) = some v := E.adjustmentSeed_spec.mpr
      ⟨hShort,fun i hi hi' => hPre' i hi (hi'.trans_le hRead'.early.2)⟩
    have h₁ := backward_pure (T := T) hSeed
    have h₂ := backward_pure (T := T) hSeed'
    have hE₀ : product T f (s+A.earlyEnd) d = product T v (s+A.earlyEnd) d := product_congr T hSd hPre
    have hEnd' : s'+A.earlyEnd ≤ d := by
      have h := hRead'.early.2
      change s'+A.earlyEnd+E.adjustLength ≤ d at h
      omega
    have hE₁ : product T f' (s'+A.earlyEnd) d = product T v (s'+A.earlyEnd) d :=
      product_congr T hEnd' hPre'
    change A.backward f s = product T v (s'+A.earlyEnd) (s+A.earlyEnd) at h₁
    change A.backward f' s' = product T v (E.normalize v s'+A.earlyEnd) (s'+A.earlyEnd) at h₂
    change E.normalize v s'=s' at hStd
    have hLe : s'+A.earlyEnd ≤ s+A.earlyEnd := by dsimp [s']; omega
    rw [h₁,h₂,hE₀,hE₁,←product_append T v hLe hSd,hStd]
    simp only [product,piece,sub_self,Int.toNat_zero]
    change _ = T 1 * _
    rw [map_one,one_mul]
  have hClock' : E.clock (E.adjustedAnchor f v q-A.referenceOrigin s) =
      E.clock (E.adjustedAnchor f' v q-A.referenceOrigin s') := by
    have hAdj : E.adjustedAnchor f v q = E.adjustedAnchor f' v q := by
      have h : AgreesOn f f' q (q+E.adjustLength) := fun i hi _ => (complete_after f v hi).symm
      simp only [Parameters.adjustedAnchor,E.adjustmentSeed_congr h]
    have hDiff : E.adjustedAnchor f v q-A.referenceOrigin s =
        (E.adjustedAnchor f' v q-A.referenceOrigin s') + (E.normalize v s-s) := by
      unfold Plan.referenceOrigin
      rw [hAdj]
      dsimp [s']
      ring
    rw [hDiff,map_add,hClock,add_zero]
  have hCorr : outerCorrection A T E C β f s d (E.adjustedAnchor f v q) =
      outerCorrection A T E C β f' s' d (E.adjustedAnchor f' v q) := by
    dsimp only [outerCorrection]
    rw [hClock']
    cases C.offChoice (E.clock (E.adjustedAnchor f' v q-A.referenceOrigin s')) with
    | none =>
      have h₁ := pure_prediction_diagonal (T := T) hB hRead hOrder hPre hShort hβ
      have h₂ := pure_prediction_diagonal (T := T) hB hRead' hOrder' hPre' hShort hβ
      exact h₁.trans h₂.symm
    | some p => rcases p with ⟨i,j⟩; simp only [hPatch]
  have hProd : product T f d u = product T f' d u := by
    apply product_congr_in_bounds T (complete_agrees (b := u) he) hSd le_rfl
  simp only [completedCorrection,sigma,hActual.1,hActual.2.1,hActual.2.2,
    hCompleted.1,hCompleted.2.1,hCompleted.2.2,ite_true]
  change action M (product T f d u) (outerCorrection A T E C β f s d (E.adjustedAnchor f v q)) =
    action M (product T f' d u) (outerCorrection A T E C β f' s' d (E.adjustedAnchor f' v q))
  rw [hProd,hCorr]

set_option maxHeartbeats 900000 in
/-- Terminal data for the standard completion follow from the actual middle
head and its first disagreement. -/
theorem middle_completion_actual {f v : ℤ → α} {s q : ℤ}
    (hB : 0 < B) (H₀ : E.Bounds) (hShort : DeepCross.ShortPeriod E.searches.d v)
    (he : AgreesOn f v (s+S.earlyEnd) q) (hStd : E.normalize v (E.normalize v s) = E.normalize v s)
    (hClock : E.clock (E.normalize v s-s) = 0)
    (hη : E.η f s = none) (hζ : E.ζ f s = none) (hSeed : E.seed f (E.center s) = some v)
    (hDis : (E.evaluate f s).disagreement = some q) (hRegular : (E.evaluate f s).regular = true)
    (hView : E.searches.Visible (E.normalize v s) q (E.center (E.normalize v s)))
    (hRead : S.SuffixWindows E s (s+S.earlyEnd) ((E.evaluate f s).ending-tailWidth E))
    (hRead' : S.SuffixWindows E (E.normalize v s) (E.normalize v s+S.earlyEnd) ((E.evaluate f s).ending-tailWidth E))
    (hOrder : S.AnchorOrder s ((E.evaluate f s).ending-tailWidth E))
    (hOrder' : S.AnchorOrder (E.normalize v s) ((E.evaluate f s).ending-tailWidth E))
    (hD : (E.evaluate f s).ending-tailWidth E ≤ q) (hβ : ∀ x, β (predictedCell x x) = 0) :
    sigma (S.plan T E) T E C β f s (E.normalize v s+40*E.scale.width) =
      completedCorrection (S.plan T E) T E C β f v (E.normalize v s) q := by
  obtain ⟨q₀,b,hq,hb,ho,he',_⟩ := DeepKeep.unmarked_regular_data hη hSeed hRegular
  obtain rfl := Option.some.inj (hDis.symm.trans ho)
  have hfirst := EpisodeTerminal.Parameters.mismatch_found hq
  have hEval : E.evaluate f s = E.unmarked f s v := by simp [Parameters.evaluate,hη,hSeed]
  have hAnchor : (E.evaluate f s).anchor = E.adjustedAnchor f v q := by
    simp [hEval,Parameters.unmarked,hq,hb,hζ]
  obtain ⟨hη',hζ',hSeed',hQ'⟩ := completion_head hView hShort hfirst.1.1 (by omega :
    q-E.normalize v s < E.scale.stop)
  have hResult : (E.evaluate (complete f v q) (E.normalize v s)).regular = true ∧
      (E.evaluate (complete f v q) (E.normalize v s)).ending = (E.evaluate f s).ending ∧
      (E.evaluate (complete f v q) (E.normalize v s)).anchor = E.adjustedAnchor (complete f v q) v q := by
    rw [he']
    simp [Parameters.evaluate,hη',hζ',hSeed',Parameters.unmarked,hStd,hQ',hb]
  exact middle_completed_sigma hB hShort he (H₀.normalization v s).2 hStd hClock ⟨hRegular,rfl,hAnchor⟩
    hResult hRead hRead' hOrder hOrder' hD hβ


end StarHeight.EarlyState
