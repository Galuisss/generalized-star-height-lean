module

public import StarHeight.DeepPromise

@[expose] public section

namespace StarHeight.EarlyPlan.Program

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers EarlyState
open EpisodeTerminal EpisodeTerminal.Parameters DeepHead DeepStop DeepTracking
open DeepLanguage DeepFilter DeepPhysical
open scoped Classical Computability

variable {α W M X ι : Type*} [AddCommGroup W] [Monoid M] [Fintype M]
variable {g K r d N h : ℕ} (P : Program α W M g K r d N)
variable (E : Tests α W ι (Space M × Memory M g K r) (Space M))
variable (B : Mail α W M X g K r d N h P) (tag : ι → Message M X g K r h)
local notation "J" => EarlyPlan.Join α M g K r

set_option maxHeartbeats 1600000 in
/-- On an uninterrupted continuation, a selected copy reaches the true
word end after whole blocks of physical padding. -/
theorem picked_uninterrupted_cover {f v : ℤ → α} {s k e : ℤ} {i : ι} {left : J}
    (hPayload : E.payload = P.payload B tag (fun v i => (E.positions v).offset i))
    (hTerm : E.terminal = P.E) (hPadN : E.terminal.scale.restartLength = E.padLength)
    (hScale : E.scales.N = E.terminal.scale.restartLength)
    (hEll : E.scales.ell ∣ E.scales.N) (hClock : E.terminal.clock E.scales.N = 0)
    (bounds : E.terminal.Bounds) (hG : 0 < E.scales.G)
    (hLimit : E.terminal.scale.restartLength ≤ E.limit) (hOffset : 0 ≤ (E.positions v).offset i)
    (hMargin : (E.positions v).offset i + E.scales.G < E.terminal.scale.restartLength)
    (hAux : ∀ u : ℤ → α, ∀ t, E.legal u t ↔ E.legal (fun x => u (x+t)) 0)
    (hCenter : E.terminal.center s ≤ k) (hS : E.SendAt f v s k left.1 i) (hsk : s < k)
    (hs : P.run.Reach f s) (he : P.run.Reach f e) (hse : s < e)
    (hPure : AgreesOn f v (E.terminal.center s) e) (hIncoming : left.2 <+: piece f s k)
    (hStd : ∀ n : ℕ, 0 < n →
      (data E.terminal f v s (E.contact f s)).base + (n : ℤ)*E.terminal.scale.restartLength +
        E.terminal.scale.stop ≤ e →
      StandardHead E.terminal f v
        ((data E.terminal f v s (E.contact f s)).base + (n : ℤ)*E.terminal.scale.restartLength))
    (hLegal : ∀ n : ℕ, E.legal v (k+(n:ℤ)*E.padLength))
    (hWide : Decodes E.scales E.terminal.clock E.terminal.badClock (E.positions v) (E.indices v)
      E.early k (wideObservation e E.adjustmentBounds) i) :
    ∃ right : J, right.2 = [] ∧ Nonempty (DeepCover E f s e left right true) := by
  let A := E.terminal
  let base := (data A f v s (E.contact f s)).base
  let p := (E.positions v).offset i
  have hk : k = base+p := hS.2.1
  have hN : 11*A.scale.width < A.scale.restartLength := by rw [show A=P.E from hTerm]; exact P.long
  have h₀ : Boundaries A f 0 s := by rw [show A=P.E from hTerm]; exact hs
  have h₁ : Boundaries A f 0 e := by rw [show A=P.E from hTerm]; exact he
  have hWhole : Boundaries A f s e := h₁.drop_prefix bounds hN h₀ hse.le
  have hFields := hS.2.2.2.1
  let fields : Fields := ⟨(E.positions v).row i,(E.positions v).middle i,E.normalizeShift v i⟩
  obtain ⟨n,hFit,hPads,hStop⟩ := uninterrupted_coverage_with_padding bounds hFields hN hWhole hse hPure
    hG hOffset hMargin (by rwa [←hk]) hStd hPadN hAux (fun n => by rw [←hk]; exact hLegal n)
    fields (fun _ => False)
  let l := k+(n:ℤ)*A.scale.restartLength
  have hFits : l+E.scales.G ≤ e := by
    change base+p+(n:ℤ)*A.scale.restartLength+E.scales.G ≤ e at hFit
    simpa only [l,hk] using hFit
  have hNP := bounds.width_pos A
  have hkl : k ≤ l := le_add_of_nonneg_right (mul_nonneg (by positivity) (by omega))
  have hPad : E.Padding f k l := by unfold Tests.Padding; simpa only [l,hk] using hPads
  have hL : l = k+(n:ℤ)*E.scales.N := by rw [hScale]
  have hLegal' : E.legal v l := by dsimp only [l,A]; rw [hPadN]; exact hLegal n
  have hEnd : e-(base+(n:ℤ)*A.scale.restartLength)=A.scale.restartLength := by
    cases hStop with
    | endOfWord h => exact h
  exact ⟨_,rfl,P.deepCover_uninterrupted E B tag hPayload hScale hEll hClock hG.le hLimit hOffset
    n hsk hkl hL hS hPad hLegal' (fun x hx hx' => hPure x (hCenter.trans (hkl.trans hx)) hx')
    hFits hWide hEnd hIncoming⟩

end StarHeight.EarlyPlan.Program
