module

public import StarHeight.EpisodeEarlyFrame
public import StarHeight.EpisodeOuterTranslation

@[expose] public section

namespace StarHeight.EarlyState

open OAI.GeneralizedStarHeight WordIntervals RightRegular
open StreamShift (shift)
open EpisodeOuter EpisodeTerminal
open scoped Classical

variable {α M W : Type*} [Monoid M] [Fintype M] [AddCommGroup W] {g B : ℕ} [NeZero g]
  {S : Sources α g B} {T : FreeMonoid α →* M} {E : Parameters α W}
  {C : ClockTests (Tag M g B) W} {β : (Fin g → Entry M) → V M}

theorem diagonal_translate (H : E.Covariant) (hB : (0:ℤ) < B) (hSlope : 0 ≤ S.references.rightSlope)
    (f : ℤ → α) (s u a : ℤ) :
    diagonal (S.plan T E) T β (shift f a) (s+a) (u+a) = diagonal (S.plan T E) T β f s u := by
  obtain ⟨_,_,hp,ha⟩ := S.plan_translate T E hB hSlope H.normalize f s a
  unfold diagonal
  rw [ha]
  cases (S.plan T E).mainAnchors f s with
  | none => rfl
  | some anchors =>
    have h (j : Fin g) : product T (shift f a) (anchors j.castSucc+a) (anchors j.succ+a) =
      product T f (anchors j.castSucc) (anchors j.succ) := StreamShift.product T f _ _ a
    simp only [Option.map_some,Plan.products,StreamShift.product,hp,h]

theorem outerCorrection_translate (H : E.Covariant) (hB : (0:ℤ) < B)
    (hSlope : 0 ≤ S.references.rightSlope) (f : ℤ → α) (s d Q a : ℤ) :
    outerCorrection (S.plan T E) T E C β (shift f a) (s+a) (d+a) (Q+a) =
      outerCorrection (S.plan T E) T E C β f s d Q := by
  let A := S.plan T E
  have hQ : Q+a - A.referenceOrigin (s+a) = Q - A.referenceOrigin s := by
    unfold Plan.referenceOrigin
    ring
  have hI : s+a+A.earlyEnd = s+A.earlyEnd+a := by ring
  obtain ⟨_,hb,_,_⟩ := S.plan_translate T E hB hSlope H.normalize f s a
  change A.backward (shift f a) (s+a) = A.backward f s at hb
  change outerCorrection A T E C β (shift f a) (s+a) (d+a) (Q+a) = outerCorrection A T E C β f s d Q
  simp only [outerCorrection,hQ]
  cases C.offChoice (E.clock (Q-A.referenceOrigin s)) with
  | none => exact diagonal_translate H hB hSlope f s d a
  | some edge => cases edge; simp only [hI,StreamShift.product,hb]

theorem sigma_translate (H : E.Covariant) (hB : (0:ℤ) < B) (hSlope : 0 ≤ S.references.rightSlope)
    (f : ℤ → α) (s u a : ℤ) :
    sigma (S.plan T E) T E C β (shift f a) (s+a) (u+a) = sigma (S.plan T E) T E C β f s u := by
  simp only [sigma,E.evaluate_translate H,Parameters.Result.translate]
  rw [show (E.evaluate f s).ending+a-tailWidth E = (E.evaluate f s).ending-tailWidth E+a by ring,
    StreamShift.product,outerCorrection_translate H hB hSlope f s _ _ a]

theorem completedCorrection_translate (H : E.Covariant) (hB : (0:ℤ) < B)
    (hSlope : 0 ≤ S.references.rightSlope) (f v : ℤ → α) (s q a : ℤ) :
    completedCorrection (S.plan T E) T E C β (shift f a) (shift v a) (s+a) (q+a) =
      completedCorrection (S.plan T E) T E C β f v s q := by
  unfold completedCorrection
  rw [complete_translate,add_right_comm s a, sigma_translate H hB hSlope]

theorem rho_translate (H : E.Covariant) (hB : (0:ℤ) < B) (hSlope : 0 ≤ S.references.rightSlope)
    (f : ℤ → α) (s a : ℤ) :
    rho (S.plan T E) T E C β (shift f a) (s+a) = rho (S.plan T E) T E C β f s := by
  simp only [rho,E.evaluate_translate H,Parameters.Result.translate]
  cases (E.evaluate f s).seed <;> cases (E.evaluate f s).disagreement <;> try rfl
  rename_i v q
  simp only [Option.map_some,add_sub_add_right_eq_sub,add_right_comm q a (15*E.scale.width),
    add_left_inj,completedCorrection_translate H hB hSlope]

theorem commonTail_translate (H : E.Covariant) (hB : (0:ℤ) < B) (hSlope : 0 ≤ S.references.rightSlope)
    (f : ℤ → α) (s a : ℤ) :
    commonTail (S.plan T E) T E C β (shift f a) (s+a) = commonTail (S.plan T E) T E C β f s := by
  simp only [commonTail,rho_translate H hB hSlope,E.evaluate_translate H,Parameters.Result.translate,
    add_right_comm ((E.evaluate f s).base) a (40*E.scale.width), StreamShift.product]

theorem familyOne_translate (H : E.Covariant) (hB : (0:ℤ) < B) (hSlope : 0 ≤ S.references.rightSlope)
    (f : ℤ → α) (s a : ℤ) :
    familyOne (S.plan T E) T E C β (shift f a) (s+a) = familyOne (S.plan T E) T E C β f s := by
  simp only [familyOne,rho_translate H hB hSlope,commonTail_translate H hB hSlope,
    E.evaluate_translate H,Parameters.Result.translate,
    add_right_comm ((E.evaluate f s).base) a (40*E.scale.width),
    add_right_comm s a (S.plan T E).earlyEnd,StreamShift.product,sigma_translate H hB hSlope]

theorem familyTwo_translate (H : E.Covariant) (hB : (0:ℤ) < B) (hSlope : 0 ≤ S.references.rightSlope)
    (f : ℤ → α) (s a : ℤ) :
    familyTwo (S.plan T E) T E C β (shift f a) (s+a) = familyTwo (S.plan T E) T E C β f s := by
  simp only [familyTwo,E.evaluate_translate H,Parameters.Result.translate,
    add_right_comm s a (S.plan T E).earlyEnd,StreamShift.product,sigma_translate H hB hSlope]

set_option maxHeartbeats 900000 in
theorem atContact_translate (H : E.Covariant) (hB : (0:ℤ) < B) (hSlope : 0 ≤ S.references.rightSlope)
    (f : ℤ → α) (s h a : ℤ) :
    atContact (S.plan T E) T E C β (shift f a) (s+a) (h+a) =
    atContact (S.plan T E) T E C β f s h := by
  simp only [atContact,commonTail_translate H hB hSlope]
  apply congrArg (fun front => Frame.mk front (commonTail (S.plan T E) T E C β f h))
  funext m
  simp only [contactFront,E.evaluate_translate H,Parameters.Result.translate,E.η_translate,
    StreamShift.map_none,add_right_comm ((E.evaluate f h).base) a (40*E.scale.width),
    add_right_comm s a (S.plan T E).earlyEnd,StreamShift.product,diagonal_translate H hB hSlope]

theorem markedException_translate (H : E.Covariant) (f : ℤ → α) (s h a : ℤ) :
    MarkedException E (shift f a) (s+a) (h+a) ↔ MarkedException E f s h := by
  simp only [MarkedException,E.exceptional_translate H,E.headFault_translate H,E.evaluate_translate H,
    Parameters.Result.translate,E.η_translate,ne_eq,StreamShift.map_none,E.headBase_translate f h a H.normalize]
  cases hq : (E.evaluate f s).disagreement with
  | none => simp
  | some q => simp [show q+a-(E.headBase f h+a)=q-E.headBase f h by ring]

theorem frame_translate (H : E.Covariant) (hB : (0:ℤ) < B) (hSlope : 0 ≤ S.references.rightSlope)
    (contact : (ℤ → α) → ℤ → Option ℤ) (f : ℤ → α) (s a : ℤ)
    (hc : contact (shift f a) (s+a) = (contact f s).map (·+a)) :
    frame (S.plan T E) T E C β contact (shift f a) (s+a) = frame (S.plan T E) T E C β contact f s := by
  simp only [frame,E.headFault_translate H,familyOne_translate H hB hSlope,hc]
  cases contact f s with
  | none => simp only [Option.map_none,familyTwo_translate H hB hSlope]
  | some h =>
    simp only [Option.map_some,E.evaluate_translate H,Parameters.Result.translate,markedException_translate H,
      familyTwo_translate H hB hSlope,atContact_translate H hB hSlope]


end StarHeight.EarlyState

namespace StarHeight.EpisodeOuter

open OAI.GeneralizedStarHeight WordIntervals RightRegular
open StreamShift (shift)
open EpisodeTerminal EarlyState
open scoped Classical

variable {α M W : Type*} [Nonempty α] [Monoid M] [Fintype M] [AddCommGroup W] {g B : ℕ} [NeZero g]
  {S : Sources α g B} {T : FreeMonoid α →* M} {E : Parameters α W}
  {C : ClockTests (Tag M g B) W} {β : (Fin g → Entry M) → V M}

theorem WordReads.actual_at (R : WordReads (S.plan T E) T E C β) (H : E.Covariant)
    {w : List α} {f : ℤ → α} {s : ℤ} (hw : w ∈ R.code.episodes) (hf : Realizes w s f) :
    (E.evaluate f s).ending = s+w.length ∧ (E.evaluate f s).regular = R.code.kind (w.take R.code.head) := by
  let f₀ := StreamShift.shift f (-s)
  have hf₀ : Realizes w 0 f₀ := by simpa only [add_neg_cancel] using StreamShift.realizes hf (-s)
  have hEval : E.evaluate f₀ 0 = (E.evaluate f s).translate (-s) := by
    simpa only [add_neg_cancel] using E.evaluate_translate H f s (-s)
  obtain ⟨hEnd,hK⟩ := R.actual w hw f₀ hf₀
  rw [hEval] at hEnd hK
  change (E.evaluate f s).ending-s = w.length at hEnd
  exact ⟨by omega,hK⟩


/-- The word shift is the outer correction transported to the end, independently
of the episode's absolute position in a stream. -/
theorem WordReads.shift_eq_at (R : WordReads (S.plan T E) T E C β)
    (H : E.Covariant) (hB : (0:ℤ) < B) (hSlope : 0 ≤ S.references.rightSlope) (restartShift : List α → V M)
    {w : List α} {f : ℤ → α} {s : ℤ} (hw : w ∈ R.code.regular) (hf : Realizes w s f) :
    R.shift restartShift w = sigma (S.plan T E) T E C β f s (E.evaluate f s).ending := by
  let f₀ := StreamShift.shift f (-s)
  have hf₀ : Realizes w 0 f₀ := by simpa only [add_neg_cancel] using StreamShift.realizes hf (-s)
  have hEval : E.evaluate f₀ 0 = (E.evaluate f s).translate (-s) := by
    simpa only [add_neg_cancel] using E.evaluate_translate H f s (-s)
  obtain ⟨hend,hclass⟩ := R.actual w hw.1 f₀ hf₀
  have hEnd : (E.evaluate f s).ending + -s = (w.length : ℤ) := by
    rw [← hend, hEval]
    rfl
  have hClass := hclass.trans hw.2
  have hShift := sigma_translate (T := T) (C := C) (β := β) H hB hSlope f s (E.evaluate f s).ending (-s)
  rw [add_neg_cancel,hEnd] at hShift
  rw [←hShift, R.shift_eq restartShift hw hf₀]
  change action M (product T f₀ (w.length-tailWidth E) w.length) (R.baseAt hw hf₀) =
    sigma (S.plan T E) T E C β f₀ 0 w.length
  dsimp only [sigma]
  rw [hend,ite_eq_left hClass]
  have hb : outerCorrection (S.plan T E) T E C β f₀ 0 (w.length-tailWidth E)
      (E.evaluate f₀ 0).anchor = R.baseAt hw hf₀ :=
    outerCorrection_eq (S.plan T E) T E C β f₀ 0 _ _ _ (R.patch w hw f₀ hf₀) (R.order w hw f₀ hf₀)
  rw [hb]

end StarHeight.EpisodeOuter
