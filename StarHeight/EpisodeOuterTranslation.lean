module

public import StarHeight.EpisodeOuterAssemble

@[expose] public section

namespace StarHeight.EpisodeOuter

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers RightRegular
open StreamShift (shift)
open EpisodeLocal (References)
open scoped Classical

variable {α M W : Type*} [Monoid M] [Fintype M] [AddCommGroup W] {g B : ℕ}

omit [Fintype M] in
private theorem Sources.raw_index_translate (S : Sources α g B) (hB : (0:ℤ) < B)
    (hSlope : 0 ≤ S.references.rightSlope) (f : ℤ → α) (s a : ℤ) :
    (S.raw (M := M)).index (shift f a) (s+a) = (S.raw (M := M)).index f s := by
  let t := s+S.lag
  have hL := S.references.left_translate f t a
  have hR := S.references.right_translate f B t a hB hSlope
  change ((S.references.references (shift f a)).select B (s+a+S.lag)).elim 0 _ = _
  rw [add_right_comm s a S.lag]
  change ((S.references.references (shift f a)).select B (t+a)).elim 0 _ =
    ((S.references.references f).select B t).elim 0 _
  unfold References.select
  rw [hL,hR]
  cases (S.references.references f).left t <;> cases (S.references.references f).right B t <;>
    simp [show (S.raw (M := M)).referenceOrigin (s+a) = (S.raw (M := M)).referenceOrigin s+a by
      unfold Plan.referenceOrigin; ring]

omit [Fintype M] in
private theorem Sources.raw_mainAnchors_translate (S : Sources α g B) (hB : (0:ℤ) < B)
    (hSlope : 0 ≤ S.references.rightSlope) (f : ℤ → α) (s a : ℤ) :
    (S.raw (M := M)).mainAnchors (shift f a) (s+a) =
      ((S.raw (M := M)).mainAnchors f s).map (fun p j => p j+a) := by
  let A := S.raw (M := M)
  let t := A.referenceOrigin s
  have ht : A.referenceOrigin (s+a) = t+a := add_right_comm s a S.lag
  have hu : A.index (shift f a) (s+a) = A.index f s := S.raw_index_translate (M := M) hB hSlope f s a
  have hL : (A.references (shift f a)).left (t+a) = ((A.references f).left t).map (·+a) :=
    S.references.left_translate f t a
  have hR : (A.references (shift f a)).right B (t+a) = ((A.references f).right B t).map (·+a) :=
    S.references.right_translate f B t a hB hSlope
  have hE : outerSearch (A.extra (shift f a)) (t+a) (A.index f s) =
    (outerSearch (A.extra f) t (A.index f s)).map (·+a) := S.extra.search_translate f t _ a
  have hO (j : Fin (g+1)) : outerSearch (A.ordinary (shift f a) j) (t+a) (A.index f s) =
    (outerSearch (A.ordinary f j) t (A.index f s)).map (·+a) := (S.ordinary j).search_translate f t _ a
  have hs (p : Fin (g+1) → ℤ) : A.mainAnchors (shift f a) (s+a) = some p ↔
      A.mainAnchors f s = some (fun i => p i-a) := by
    rw [A.mainAnchors_spec, A.mainAnchors_spec, ht, hu, hL, hR, hE]
    change _ ↔ (A.references f).right B t ≠ none ∧
      ((A.references f).left t ≠ none → outerSearch (A.extra f) t (A.index f s) ≠ none) ∧ _
    simp only [hO,ne_eq,StreamShift.map_none]
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun j => ?_
    cases ho : outerSearch (A.ordinary f j) t (A.index f s) with
    | none => simp
    | some z => simp only [Option.map_some,Option.some.injEq]; omega
  change A.mainAnchors (shift f a) (s+a) = (A.mainAnchors f s).map (fun p j => p j+a)
  cases he : A.mainAnchors f s with
  | none =>
    cases h' : A.mainAnchors (shift f a) (s+a) with
    | none => rfl
    | some p => have hn := (hs p).mp h'; rw [he] at hn; cases hn
  | some p =>
    apply (hs (fun j => p j+a)).mpr
    simpa only [add_sub_cancel_right] using he

omit [Monoid M] [Fintype M] in
private theorem shift_period {d : ℕ} (v : Params.ShortStream α d) (a : ℤ) :
    (v.shift (-a)).period = v.period := by
  apply Nat.find_congr'
  intro n
  exact and_congr_right fun _ => Params.periodic_shiftStream (-a) n

private theorem Sources.predictedFrom_translate (S : Sources α g B) (T : FreeMonoid α →* M)
    (E : EpisodeTerminal.Parameters α W) (hB : (0:ℤ) < B) (hSlope : 0 ≤ S.references.rightSlope)
    (hnorm : ∀ v s a, E.normalize (shift v a) (s+a) = E.normalize v s+a)
    (v : Params.ShortStream α E.searches.d) (s a : ℤ) :
    S.raw.predictedFrom T E (v.shift (-a)) (s+a) = S.raw.predictedFrom T E v s := by
  let A := S.raw (M := M)
  let r := s+A.earlyEnd
  let δ := s-E.normalize v.val s
  let b := (-δ) % (v.period * (Fintype.card M).factorial : ℕ)
  have hv : (v.shift (-a)).val = shift v.val a := by
    funext i
    simp [Params.ShortStream.shift,Params.shiftStream,shift,sub_eq_add_neg]
  unfold Plan.predictedFrom
  simp only [shift_period,hv,hnorm,add_sub_add_right_eq_sub]
  have hp1 := StreamShift.product T v.val r (r+b) a
  have hp2 := StreamShift.product T v.val (r-δ) r a
  change Prediction.mk (product T (shift v.val a) (s+a+A.earlyEnd) (s+a+A.earlyEnd+b))
      (product T (shift v.val a) (s+a+A.earlyEnd-δ) (s+a+A.earlyEnd)) _ = _
  rw [show s+a+A.earlyEnd=r+a by dsimp [r];ring,
    show r+a+b=r+b+a by ring,show r+a-δ=r-δ+a by ring,hp1,hp2]
  congr 1
  rw [S.raw_mainAnchors_translate (M := M) hB hSlope]
  cases (S.raw (M := M)).mainAnchors v.val s with
  | none => rfl
  | some p =>
    funext j
    exact StreamShift.product T v.val (p j.castSucc) (p j.succ) a

theorem Sources.predict_translate (S : Sources α g B) (T : FreeMonoid α →* M)
    (E : EpisodeTerminal.Parameters α W) (hB : (0:ℤ) < B) (hSlope : 0 ≤ S.references.rightSlope)
    (hnorm : ∀ v s a, E.normalize (shift v a) (s+a) = E.normalize v s+a)
    (f : ℤ → α) (s a : ℤ) : S.raw.predict T E (shift f a) (s+a) = S.raw.predict T E f s := by
  have h := EpisodeTerminal.finiteSeed_translate
    (by exact_mod_cast E.adjustMin : (E.searches.d : ℤ)^2 ≤ E.adjustLength) f (s+S.earlyEnd) a
  have hpos : (s+S.earlyEnd)+a=s+a+S.earlyEnd := by ring
  rw [hpos] at h
  change E.adjustmentSeed (shift f a) (s+a+S.earlyEnd) =
    (E.adjustmentSeed f (s+S.earlyEnd)).map (fun v => shift v a) at h
  unfold Plan.predict
  cases he : E.adjustmentSeed f (s+S.earlyEnd) with
  | none =>
    rw [he,Option.map_none] at h
    simp [Sources.raw, h, he]
  | some v =>
    let w : Params.ShortStream α E.searches.d := ⟨v, (E.adjustmentSeed_spec.mp he).1⟩
    let w' := w.shift (-a)
    have hv : w'.val = shift v a := by
      funext i
      simp [w',w,Params.ShortStream.shift,Params.shiftStream,shift,sub_eq_add_neg]
    have h' : E.adjustmentSeed (shift f a) (s+a+S.earlyEnd) = some w'.val := by rw [h,he,Option.map_some,hv]
    have hExist : ∃ u : Params.ShortStream α E.searches.d, E.adjustmentSeed f (s+S.earlyEnd) = some u.val := ⟨w,he⟩
    have hExist' : ∃ u : Params.ShortStream α E.searches.d,
        E.adjustmentSeed (shift f a) (s+a+S.earlyEnd) = some u.val := ⟨w',h'⟩
    have heq : hExist.choose = w := Subtype.ext (Option.some.inj (hExist.choose_spec.symm.trans he))
    have heq' : hExist'.choose = w' := Subtype.ext (Option.some.inj (hExist'.choose_spec.symm.trans h'))
    change (if hp : ∃ u : Params.ShortStream α E.searches.d,
      E.adjustmentSeed (shift f a) (s+a+S.earlyEnd) = some u.val then
        S.raw.predictedFrom T E hp.choose (s+a) else _) =
      (if hp : ∃ u : Params.ShortStream α E.searches.d,
      E.adjustmentSeed f (s+S.earlyEnd) = some u.val then S.raw.predictedFrom T E hp.choose s else _)
    rw [dite_eq_left hExist',dite_eq_left hExist,heq,heq']
    exact S.predictedFrom_translate T E hB hSlope hnorm w s a

theorem Sources.plan_translate (S : Sources α g B) (T : FreeMonoid α →* M)
    (E : EpisodeTerminal.Parameters α W) (hB : (0:ℤ) < B) (hSlope : 0 ≤ S.references.rightSlope)
    (hnorm : ∀ v s a, E.normalize (shift v a) (s+a) = E.normalize v s+a)
    (f : ℤ → α) (s a : ℤ) :
    (S.plan T E).forward (shift f a) (s+a) = (S.plan T E).forward f s ∧
    (S.plan T E).backward (shift f a) (s+a) = (S.plan T E).backward f s ∧
    (S.plan T E).prediction (shift f a) (s+a) = (S.plan T E).prediction f s ∧
    (S.plan T E).mainAnchors (shift f a) (s+a) = ((S.plan T E).mainAnchors f s).map (fun p j => p j+a) := by
  have hp := S.predict_translate T E hB hSlope hnorm f s a
  exact ⟨congrArg Prediction.forward hp,congrArg Prediction.backward hp,congrArg Prediction.entries hp,
    S.raw_mainAnchors_translate (M := M) hB hSlope f s a⟩

end StarHeight.EpisodeOuter
