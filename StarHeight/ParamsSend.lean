module

public import StarHeight.ParamsSendRecord
public import StarHeight.ParamsDeepLocal
public import StarHeight.ParamsAdvancedLate
public import StarHeight.EpisodeEarlyTransport

/-! The concrete sending payload uses the visible prefix and commutes with translation. -/

@[expose] public section

open OAI.GeneralizedStarHeight LocalMarkers WordIntervals RightRegular
open StarHeight.EarlyPlan StarHeight.EpisodeTerminal StarHeight.EpisodeOuter StarHeight.EarlyState
open StarHeight.DeepHead StarHeight.DeepTracking StarHeight.DeepLocal
open scoped Classical

namespace StarHeight.EarlyPlan.Program

variable {α M W : Type*} [Monoid M] [Fintype M] [AddCommGroup W]
  {g K r d N : ℕ} (P : Program α W M g K r d N)

theorem pivot_translate (H : P.E.Covariant) (f v : ℤ → α) (s a : ℤ) :
    P.pivot (StreamShift.shift f a) (StreamShift.shift v a) (s+a) = P.pivot f v s+a := by
  have hShift (w : ℤ → α) : Params.shiftStream w (-a) = StreamShift.shift w a := by
    funext i
    simp [Params.shiftStream,StreamShift.shift,sub_eq_add_neg]
  have h := DeepHead.data_translate H f v s (-a) (P.contactOrigin f s)
  simp only [hShift,sub_neg_eq_add,←P.contactOrigin_translate H] at h
  simpa only [Program.pivot,DeepHead.moveBase,sub_neg_eq_add] using congrArg BaseData.base h

theorem through_translate (H : P.E.Covariant) (f v : ℤ → α) (s a : ℤ) (mem : Memory M g K r) :
    P.through (StreamShift.shift f a) (StreamShift.shift v a) (s+a) mem = P.through f v s mem := by
  simp only [through,point,P.tuple_translate,P.pivot_translate H,add_right_comm s a P.I,
    add_right_comm (P.pivot f v s) a (40*P.E.scale.width),StreamShift.product]

theorem sendState_translate (H : P.E.Covariant) (front : (ℤ → α) → ℤ → ℤ → M → EndMap M)
    (hFront : ∀ f s t a, front (StreamShift.shift f a) (s+a) (t+a) = front f s t)
    (f v : ℤ → α) (s a : ℤ) (x : Space M) (mem : Memory M g K r) :
    P.sendState front (StreamShift.shift f a) (StreamShift.shift v a) (s+a) x mem = P.sendState front f v s x mem := by
  unfold sendState
  rw [Scheme.contact_shift H f s a]
  cases hc : P.S.contact P.A f s with
  | none =>
    simp only [Option.map_none,point,P.pivot_translate H,
      add_right_comm (P.pivot f v s) a (40*P.E.scale.width),StreamShift.product]
  | some p =>
    obtain ⟨k,t⟩ := p
    simp only [Option.map_some,hFront,add_sub_add_right_eq_sub,add_right_comm s a P.I,
      StreamShift.product,P.tuple_translate]

end StarHeight.EarlyPlan.Program

namespace StarHeight.Params.EarlyScales.Concrete

variable {α M : Type*} [Fintype α] [Monoid M] [Fintype M]
  {g K r : ℕ} [NeZero g]
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j}
  {T : FreeMonoid α →* M} {E : ℤ} (B : Concrete S S.clockCorrection T E)
  (hIndex : ∀ a, j a = a.2.1.j)
  (β : EarlyState.Shift M (EarlyState.Space M) (ZMod 2) g)
  (F : (ℤ → α) → ℤ → EarlyState.Frame M) (σ : List α → V M)
  (βₒ : (Fin g → Entry M) → V M)

local notation "P" => B.program hIndex β F σ
local notation "X" => B.tests hIndex β F σ βₒ
local notation "Mail" => B.mail hIndex β F σ βₒ
local notation "U" => B.clocks.normalization B.phases E
local notation "Q" => B.clocks.placement
local notation "V₀" => B.clocks.placement.sources
local notation "π" => ((2:ℤ)^r*B.ell)

omit [Fintype α] in
private theorem shifted_stream (f : ℤ → α) (t : ℤ) : shiftStream f t = StreamShift.shift f (-t) := by
  funext i
  simp [shiftStream,StreamShift.shift]

theorem mailFront_translate (f : ℤ → α) (s t a : ℤ) :
    (Mail).front (StreamShift.shift f a) (s+a) (t+a) = (Mail).front f s t := by
  have H := B.programCovariant hIndex β F σ
  have hp : (0:ℤ) < S.outerMod := by exact_mod_cast S.outerMod_pos
  exact congrArg EarlyState.Frame.psi (EarlyState.atContact_translate (S := (V₀)) (C := B.clocks.tests)
    (T := T) (β := βₒ) H hp (Q).referenceBands.slope_nonneg f s t a)

set_option maxHeartbeats 1200000 in
theorem sendPayload_shift (i : Fin S.messageCount) (f v : ℤ → α) (s : ℤ)
    (state : Space M × Memory M g K r) (t : ℤ) (hs : (X).payload.send i f v s state) :
    (X).payload.send i (shiftStream f t) (shiftStream v t) (s-t) state := by
  let m := S.messageCode i
  let k := (P).pivot f v s+(B.streamFields v).offset i
  have H := B.programCovariant hIndex β F σ
  have hPos : B.streamFields (StreamShift.shift v (-t)) = B.streamFields v := by
    rw [←shifted_stream,B.streamFields_shift]
  change (P).dispatch (Mail) m f v s k state at hs
  change (P).dispatch (Mail) m (shiftStream f t) (shiftStream v t) (s-t)
    ((P).pivot (shiftStream f t) (shiftStream v t) (s-t)+(B.streamFields (shiftStream v t)).offset i) state
  rw [shifted_stream f,shifted_stream v,sub_eq_add_neg,(P).pivot_translate H,hPos,
    add_right_comm ((P).pivot f v s) (-t) ((B.streamFields v).offset i)]
  change (P).dispatch (Mail) m (StreamShift.shift f (-t)) (StreamShift.shift v (-t)) (s+(-t)) (k+(-t)) state
  unfold Program.dispatch at hs ⊢
  have hEncode := (P).encodeAdvanced_shift (h := S.messageRadius) (U) H f v s k (-t)
  have hBits := (P).contactBits_shift (U) H f v s (-t)
  change (Mail).encode (StreamShift.shift f (-t)) (StreamShift.shift v (-t)) (s+(-t)) (k+(-t)) =
    (Mail).encode f v s k at hEncode
  change (Mail).bit (StreamShift.shift f (-t)) (StreamShift.shift v (-t)) (s+(-t)) = (Mail).bit f v s at hBits
  rw [(P).sendState_translate H (Mail).front (B.mailFront_translate hIndex β F σ βₒ),
    (P).through_translate H,(P).deepRecord_translate,hEncode,hBits]
  exact hs

set_option maxHeartbeats 1700000 in
theorem sendPayload_local (hE : 0 ≤ E) (f f' v : ℤ → α) (s k : ℤ)
    (state : Space M × Memory M g K r) (i : Fin S.messageCount)
    (hs : (X).SendAt f v s k state i) (he : AgreesOn f f' s k) :
    (X).payload.send i f' v s state := by
  let m := S.messageCode i
  let a := (B.streamFields v).offset i
  have hS : Sender (P).E f v B.phases.Legal (P).Δ (P).I s a ((P).contactOrigin f s) ((B.streamFields v).middle i) :=
    hs.2.2.2.1
  have hk : k = (P).pivot f v s+a := hs.2.1
  obtain ⟨W,hPair⟩ := B.deepSenderWindows hIndex β F σ βₒ hE hs he
  have hContact : (P).contactOrigin f s = (P).contactOrigin f' s :=
    congrArg (fun o : Option (ℤ × ℤ) => o.map Prod.snd) hPair
  obtain ⟨hData,hS'⟩ := sender_congr he W hk.symm hS
  rw [hContact] at hS'
  have hPivot : (P).pivot f v s = (P).pivot f' v s := by
    unfold Program.pivot
    rw [←hContact]
    exact congrArg BaseData.base hData
  have hPoint : (P).point f v s = (P).point f' v s := by
    unfold Program.point
    rw [hPivot]
  let w : ShortStream α B.clocks.terminalSizes.spacing := ⟨v,((P).E.seed_spec.mp hS.seed).1⟩
  have hOffset : a = B.offsets w.template i := B.streamFields_offset w i
  have hOff := (B.offset_actual w.template i).2.2.2.1
  have hWidth := B.path_width hIndex β F σ
  have hBig := B.restart_large
  have hπ : 0 < π := by have := B.ell_pos; positivity
  have hPt : (P).point f v s ≤ k := by
    unfold Program.point
    rw [hWidth,hk,hOffset]
    omega
  have hl : s+(P).I ≤ (P).point f v s := B.path_point_early hIndex β F σ hS
  have hI : s+(P).I ≤ k := hl.trans hPt
  have hFit := B.deepSendRoom hIndex β F σ βₒ hE hs
  have hTuple := (P).tuple_congr state.2 hI he
  have hk' : k = (P).pivot f' v s+a := hk.trans (congrArg (·+a) hPivot)
  have hHead := B.encodeWindows hIndex β F σ hFit
  have hEncode : (Mail).encode f v s k = (Mail).encode f' v s k :=
    (P).encodeAdvanced_local (U) hHead he
  have hBit : (Mail).bit f v s = (Mail).bit f' v s := by
    change (P).contactBits (U) f v s = (P).contactBits (U) f' v s
    simp only [Program.contactBits,hContact]
  have hWhole := product_congr_in_bounds (P).T he (le_refl s) hPt
  have hEarly := product_congr_in_bounds (P).T he (le_refl s) hI
  have hNonneg := (P).layout_boundary_bounds (Fin.last g) |>.1
  have hThrough : (P).through f v s state.2 = (P).through f' v s state.2 := by
    unfold Program.through
    have hprod := product_congr_in_bounds (P).T he (a := s+(P).I) (by change 0 ≤ (P).I at hNonneg; omega) hPt
    rw [←hPoint,hTuple,hprod]
  have hFront (t : ℤ) {p : ℤ} (hC : (P).S.contact (P).A f s = some (p,t)) :
      (Mail).front f s t = (Mail).front f' s t := by
    have ht : (P).contactOrigin f s = some t := by simp [Program.contactOrigin,hC]
    have hB₀ : (P).pivot f v s = ((P).E.evaluate f t).base := (P).contact_base hS hC
    have hB₁ : (P).pivot f' v s = ((P).E.evaluate f' t).base :=
      (P).contact_base hS' (hPair ▸ hC)
    have hη : (P).E.η f t = (P).E.η f' t :=
      ((P).E.searches.searches_congr (W.contact_visible t ht).search he).1
    have hBase : s-5*(P).E.scale.width ≤ (P).pivot f v s :=
      (sender_base_range (P).geometry.bounds hS).1
    have hCut := B.cut_room
    have hLag : s+B.clocks.lag+(Q).lastOffset ≤ (P).point f v s := by
      unfold Program.point
      rw [hWidth] at hBase ⊢
      omega
    have hWindows : (V₀).SuffixWindows (P).E s s k :=
      (Q).suffixWindows (P).E (by have := S.earlyEnd_nonneg; change s ≤ s+S.earlyEnd; omega)
        B.patch_fits (hLag.trans hPt)
    have hDiag := EarlyState.diagonal_congr (T := T) (β := βₒ)
      (by exact_mod_cast S.outerMod_pos) hWindows ((Q).anchorOrder hLag) hPt he
    have hProd := product_congr_in_bounds T he hWindows.early.1 hPt
    change contactFront ((V₀).plan T (P).E) T (P).E βₒ f s t =
      contactFront ((V₀).plan T (P).E) T (P).E βₒ f' s t
    have hD : diagonal ((V₀).plan T (P).E) T βₒ f s ((P).pivot f v s+40*(P).E.scale.width) =
        diagonal ((V₀).plan T (P).E) T βₒ f' s ((P).pivot f v s+40*(P).E.scale.width) := hDiag
    have hProduct : product T f (s+((V₀).plan T (P).E).earlyEnd) ((P).pivot f v s+40*(P).E.scale.width) =
        product T f' (s+((V₀).plan T (P).E).earlyEnd) ((P).pivot f v s+40*(P).E.scale.width) := hProd
    unfold contactFront
    rw [←hB₀,←hB₁,←hPivot]
    simp only [hη,hD,hProduct]
  have hState : (P).sendState (Mail).front f v s state.1 state.2 =
      (P).sendState (Mail).front f' v s state.1 state.2 := by
    unfold Program.sendState
    rw [←hPair]
    cases hc : (P).S.contact (P).A f s with
    | none => simp only [←hPoint,hWhole]
    | some p =>
      obtain ⟨l,t⟩ := p
      simp only [hFront t hc,hEarly,hTuple]
  have hRecord := (P).deepRecord_congr (v := v) state.2 hI he
  have hDispatch := hs.2.2.2.2
  change (P).dispatch (Mail) m f v s ((P).pivot f v s+a) state at hDispatch
  change (P).dispatch (Mail) m f' v s ((P).pivot f' v s+a) state
  rw [←hk] at hDispatch
  rw [←hk']
  unfold Program.dispatch at hDispatch ⊢
  rw [←hState,←hThrough,←hRecord,←hEncode,←hBit]
  exact hDispatch

end StarHeight.Params.EarlyScales.Concrete
