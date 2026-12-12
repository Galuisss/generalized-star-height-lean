module

public import StarHeight.ArrivalShift
public import StarHeight.EpisodeLocalTerm

/-! What the deep receiver can compute from its own letters. When the
first discrepancy occurs too close to the end to read the adjustment,
the late term vanishes. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program
open OAI.GeneralizedStarHeight WordIntervals LocalMarkers RightRegular
open EpisodeTerminal EpisodeTerminal.Parameters EarlyState EpisodeOuter DeepStop
open DeepFilter DeepCross DeepLocal
open scoped Classical

variable {α W M X : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N h l Z : ℕ}
  (P : Program α W M g K r d N) (B : Mail α W M X g K r d N h P)
  (m : Message M X g K r h) {f f' v : ℤ → α} {k t b e : ℤ}

structure ArrivalWindow : Prop where
  size : 100*P.E.scale.width ≤ P.E.scale.restartLength
  adj : (P.E.adjustLength:ℤ) ≤ P.E.scale.width
  early : P.I ≤ P.E.scale.width
  term : ∀ f f' t mem, SkippedAt P.E f t → AgreesOn f f' t (P.E.evaluate f t).ending →
    P.localTerm f t mem = P.localTerm f' t mem
  complete_read : ∀ f f' v k t b q, t+P.E.scale.restartLength-11*P.E.scale.width ≤ b →
    k ≤ q → AgreesOn f f' k b → B.completed f v t q = B.completed f' v t q
  decode_read : ∀ head f f' v (k t b q : ℤ), k ≤ q → q+P.E.adjustLength ≤ b →
    AgreesOn f f' k b → B.decode head f v t q = B.decode head f' v t q

theorem moveRecord_congr (hk : k ≤ b) (hb : b+P.I ≤ e) (he : AgreesOn f f' k e) :
    P.moveRecord m f v k b = P.moveRecord m f' v k b := by
  have hn : 0 ≤ P.I := (P.layout_boundary_bounds _).1
  have hp : product P.T f k b = product P.T f' k b :=
    product_congr _ hk (fun i hi hi' => he _ hi (by omega))
  rw [moveRecord,moveRecord,P.nextSlots_congr (v := v) hk hb he,hp]

theorem tailProduct_congr (hb : b ≤ e) (he : AgreesOn f f' k e) :
    P.tailProduct f v k t b = P.tailProduct f' v k t b := by
  apply product_congr_in_bounds P.T (l := t+40*P.E.scale.width) (r := e)
    (f := complete f v k) (f' := complete f' v k) _ le_rfl hb
  intro i _ hi
  by_cases h : i < k
  · rw [complete_before _ _ h,complete_before _ _ h]
  · rw [complete_after _ _ (le_of_not_gt h),complete_after _ _ (le_of_not_gt h),
      he _ (le_of_not_gt h) hi]

theorem firstPartState_congr (hb : t+N ≤ e) (he : AgreesOn f f' k e) :
    P.firstPartState m f v k t = P.firstPartState m f' v k t := by
  rw [firstPartState,firstPartState,P.tailProduct_congr hb he]

theorem lateTerm_congr (H : P.ArrivalWindow B) (hb : b ≤ e) (he : AgreesOn f f' k e)
    (hfit : t+P.E.scale.restartLength-11*P.E.scale.width ≤ b) :
    P.lateTerm B m f v k t b = P.lateTerm B m f' v k t b := by
  have hm : mismatch f v k b = mismatch f' v k b :=
    mismatch_congr (fun i hi hi' => he i hi (hi'.trans_le hb))
  simp only [lateTerm,←hm]
  cases hq : mismatch f v k b with
  | none => rfl
  | some q =>
    simp only
    by_cases hh : q-t < P.E.scale.stop
    · have ht : q+P.E.adjustLength ≤ e := by
        have := H.adj
        unfold EpisodeEndpoint.Scale.stop at hh
        omega
      rw [H.decode_read _ _ _ _ _ _ _ _ (mismatch_found hq).1.2.1 ht he,
        P.tailProduct_congr hb he]
    · simp [hh]

theorem endShear_congr (H : P.ArrivalWindow B) (hb : b ≤ e) (he : AgreesOn f f' k e)
    (hfit : t+P.E.scale.restartLength-11*P.E.scale.width ≤ b) (kind : Kind) :
    P.endShear B m f v k t b kind = P.endShear B m f' v k t b kind := by
  have hm : mismatch f v k b = mismatch f' v k b :=
    mismatch_congr (fun i hi hi' => he i hi (hi'.trans_le hb))
  simp only [endShear,←hm]
  cases hq : mismatch f v k b with
  | none => rfl
  | some q =>
    simp only [H.complete_read _ _ _ _ _ _ _ (hfit.trans hb) (mismatch_found hq).1.2.1 he]

theorem arrival_congr (H : P.ArrivalWindow B)
    {next : ℤ → Prop} {fields : Fields} {G : ℤ} {kind : Kind}
    (hstop : Stops P.E f fields t G e next (mismatch f v k e) kind b)
    (hoff : k ≤ t+N) (hb : b ≤ e) (he : AgreesOn f f' k e)
    (hpromise : kind = .nextSender → b+P.I ≤ e)
    (state : Space M × Memory M g K r) :
    P.arrival B m f v k t b kind state → P.arrival B m f' v k t b kind state := by
  have hN : P.E.scale.restartLength = N := P.length
  have hB : P.E.Bounds := P.geometry.bounds
  have hπ := hB.width_pos
  have hlen := H.size
  rintro ⟨hy,hr⟩
  constructor
  · refine hy.trans ?_
    cases hq : mismatch f v k e <;> rw [hq] at hstop
    · cases hstop with
      | endOfWord h => exact P.firstPartState_congr m (by omega) he
    rename_i q
    cases hstop with
    | nextSender hlo hhi _ _ => exact P.firstPartState_congr m (by omega) he
    | absorb hlo hhi _ hs _ =>
      rw [hN] at hs hb ⊢
      have hl := (P.E.length_bounds hB f (t+N)).1
      have hi := H.early
      have hm : t+N+P.I ≤ e := by omega
      have hh : AgreesOn f f' (t+N) (P.E.evaluate f (t+N)).ending :=
        fun i ha ha' => he i (hoff.trans ha) (ha'.trans_le hb)
      simp only [deliver]
      rw [P.firstPartState_congr m (by omega : t+N ≤ e) he,
        P.moveRecord_congr m hoff hm he,
        H.term _ _ _ _ hs hh,piece_congr (by omega) hh,
        P.lateTerm_congr B m H hb he (by omega)]
    | middle _ _ _ hend =>
      have hl : t+P.E.scale.restartLength-11*P.E.scale.width ≤ b := by
        have h₀ : 0 ≤ P.E.scale.roundState (q-t) := Int.emod_nonneg _ hπ.ne'
        have hm := hB.stride_pos
        have hM : 0 < P.E.scale.modulus := P.E.same_modulus ▸ P.E.searches.B_pos
        have hx := mul_nonneg (Int.emod_nonneg (q-t) hM.ne') hm.le
        simp only [EpisodeEndpoint.Scale.unmarkedEnd,EpisodeEndpoint.Scale.lower] at hend
        split_ifs at hend <;> simp only [Option.some.injEq] at hend <;> omega
      simp only [deliver]
      rw [P.tailProduct_congr hb he,P.endShear_congr B m H hb he hl,
        P.lateTerm_congr B m H hb he hl]
    | tail hRange hPass =>
      simp only [deliver]
      rw [P.tailProduct_congr hb he]
      by_cases hlo : P.E.scale.restartLength-22*P.E.scale.width ≤ q-t
      · have hl : t+P.E.scale.restartLength-11*P.E.scale.width ≤ tailEnd P.E.scale t q := by
          unfold tailEnd;split <;> omega
        rw [P.endShear_congr B m H hb he hl,P.lateTerm_congr B m H hb he hl]
      · have hu := DeepActual.upper_ge_minimum hB (q-t)
        have hhigh : ¬ P.E.scale.upper ((q-t)%P.E.scale.modulus) ≤ q-t := by omega
        have hf : q < tailEnd P.E.scale t q := by unfold tailEnd;split <;> omega
        have hm := mismatch_keep hq hf
        have hm' := (mismatch_congr (v := v) (z := k) (limit := tailEnd P.E.scale t q)
          (fun i hi hi' => he i hi (hi'.trans_le hb))).symm.trans hm
        simp [endShear,lateTerm,hm,hm',hlo,hhigh]
  · refine hr.trans ?_
    by_cases h : kind = .nextSender
    · subst kind
      have hx : t+P.E.scale.restartLength = b := by
        cases hq : mismatch f v k e <;> rw [hq] at hstop <;> cases hstop
        rfl
      simp only [recordOut,ite_true]
      exact P.moveRecord_congr m (by omega) (hpromise rfl) he
    simp [recordOut,h]

end StarHeight.EarlyPlan.Program
