module

public import StarHeight.FrameCompletion
public import StarHeight.ParamsSendRecord

/-! Translating the physical receiver does not change the transmitted
vectors, relative cuts, or the pending record. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program
open OAI.GeneralizedStarHeight WordIntervals LocalMarkers RightRegular
open EpisodeTerminal EpisodeTerminal.Parameters EarlyState EpisodeOuter DeepStop
open Params
open scoped Classical

variable {α W M X : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N h l Z : ℕ}
  (P : Program α W M g K r d N) (B : Mail α W M X g K r d N h P)
  (m : Message M X g K r h) (f v : ℤ → α) (k t b a : ℤ)

structure CovariantMail : Prop where
  completed : ∀ f v t q a, B.completed (StreamShift.shift f a) (StreamShift.shift v a) (t+a) (q+a) =
    B.completed f v t q
  decode : ∀ u f v t q a, B.decode u (StreamShift.shift f a) (StreamShift.shift v a) (t+a) (q+a) =
    B.decode u f v t q
  term : ∀ f t a r₀, P.localTerm (StreamShift.shift f a) (t+a) r₀ = P.localTerm f t r₀

theorem tailProduct_shift :
    P.tailProduct (StreamShift.shift f a) (StreamShift.shift v a) (k+a) (t+a) (b+a) =
    P.tailProduct f v k t b := by
  rw [tailProduct,tailProduct,complete_translate,add_right_comm t a,StreamShift.product]

theorem moveRecord_shift :
    P.moveRecord m (StreamShift.shift f a) (StreamShift.shift v a) (k+a) (b+a) =
    P.moveRecord m f v k b := by
  rw [moveRecord,moveRecord,P.nextSlots_translate,StreamShift.product]

theorem firstPartState_shift :
    P.firstPartState m (StreamShift.shift f a) (StreamShift.shift v a) (k+a) (t+a) =
    P.firstPartState m f v k t := by
  rw [firstPartState,firstPartState,add_right_comm t a (N:ℤ),P.tailProduct_shift]

theorem lateTerm_shift (H : P.CovariantMail B) :
    P.lateTerm B m (StreamShift.shift f a) (StreamShift.shift v a) (k+a) (t+a) (b+a) =
    P.lateTerm B m f v k t b := by
  simp only [lateTerm,mismatch_translate]
  cases mismatch f v k b with
  | none => rfl
  | some q => simp only [Option.map_some,add_sub_add_right_eq_sub,P.tailProduct_shift,H.decode]

theorem endShear_shift (H : P.CovariantMail B) (kind : Kind) :
    P.endShear B m (StreamShift.shift f a) (StreamShift.shift v a) (k+a) (t+a) (b+a) kind =
    P.endShear B m f v k t b kind := by
  simp only [endShear,mismatch_translate]
  cases mismatch f v k b with
  | none => rfl
  | some q => simp only [Option.map_some,add_sub_add_right_eq_sub,H.completed]

theorem deliver_shift (H : P.CovariantMail B) (kind : Kind) :
    P.deliver B m (StreamShift.shift f a) (StreamShift.shift v a) (k+a) (t+a) (b+a) kind =
    P.deliver B m f v k t b kind := by
  cases kind <;> simp only [deliver,add_right_comm t a (N:ℤ),P.firstPartState_shift,
    P.tailProduct_shift,P.endShear_shift B _ _ _ _ _ _ _ H,P.lateTerm_shift B _ _ _ _ _ _ _ H,
    StreamShift.piece,P.moveRecord_shift,H.term]

theorem arrival_shift (H : P.CovariantMail B) (kind : Kind) (z : Space M × Memory M g K r) :
    P.arrival B m (StreamShift.shift f a) (StreamShift.shift v a) (k+a) (t+a) (b+a) kind z ↔
    P.arrival B m f v k t b kind z := by
  rw [arrival,arrival,P.deliver_shift B m f v k t b a H]
  simp only [recordOut,P.moveRecord_shift]

theorem covariant_actual [NeZero l] (Q : Normalization α P.E.searches.d)
    (S : Sources α l Z) (C : ClockTests (Tag M l Z) W) (β : (Fin l → Entry M) → V M)
    (H : P.E.Covariant) (hZ : (0:ℤ) < Z) (hs : 0 ≤ S.references.rightSlope)
    (hterm : ∀ f t a r₀, P.localTerm (StreamShift.shift f a) (t+a) r₀ = P.localTerm f t r₀) :
    P.CovariantMail (P.advancedMail (h := h) Q S C β) :=
  ⟨completedCorrection_translate H hZ hs,P.decodeAdvanced_shift Q H,hterm⟩

end StarHeight.EarlyPlan.Program
