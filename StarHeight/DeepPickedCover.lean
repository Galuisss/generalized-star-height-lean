module

public import StarHeight.DeepPromise
public import StarHeight.DeepVetoPlan
public import StarHeight.DeepOverrun

@[expose] public section

namespace StarHeight.EarlyPlan.Program

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers EarlyState
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint DeepHead DeepStop DeepTracking DeepCross
open DeepLanguage DeepFilter DeepPhysical DeepPhysicalSeparation
open scoped Computability Classical

variable {α W M X ι : Type*} [AddCommGroup W] [Monoid M] [Fintype M]
variable {g K r d N h : ℕ} (P : Program α W M g K r d N)
variable (E : Tests α W ι (Space M × Memory M g K r) (Space M))
variable (B : Mail α W M X g K r d N h P) (tag : ι → Message M X g K r h)
local notation "J" => EarlyPlan.Join α M g K r

set_option maxHeartbeats 2000000 in
/-- Coverage once the clock has selected a copy. Padding, the actual
receiver window and the next promise are then chosen in that order. -/
theorem picked_disagreement_cover {f v : ℤ → α} {s k q e : ℤ} {i : ι} {left : J}
    {Z : Finset ι} {T : Positions ι} {M₀ : ℕ} {tol : ℤ}
    (hPayload : E.payload = P.payload B tag (fun v i => (E.positions v).offset i))
    (hTerm : E.terminal = P.E) (hPadN : E.terminal.scale.restartLength = E.padLength)
    (hScales : E.scales = ⟨E.terminal.scale.restartLength,E.terminal.scale.stride,E.scales.G,
      E.scales.tolerance,E.terminal.lag⟩)
    (hClock : E.terminal.clock E.scales.N = 0)
    (bounds : E.terminal.Bounds) (hG : 0 < E.scales.G)
    (hRoom : 21*E.terminal.scale.width ≤ E.scales.G)
    (hLimit : 2*E.terminal.scale.restartLength+4*E.terminal.scale.width ≤ E.limit)
    (hPromiseMin : E.scales.G + (E.terminal.adjustLength : ℤ) ≤ E.promiseMin)
    (hSmallOffset : 0 ≤ (E.positions v).offset i)
    (hMargin : (E.positions v).offset i + E.scales.G <
      E.terminal.scale.restartLength-11*E.terminal.scale.width)
    (hAux : ∀ u : ℤ → α, ∀ t, E.legal u t ↔ E.legal (fun x => u (x+t)) 0)
    (hSeen : k+E.scales.G ≤ q)
    (hCenter : E.terminal.center s - s ≤ E.scales.G)
    (hCenterCut : E.terminal.center s ≤ k)
    (hS : E.SendAt f v s k left.1 i) (hsk : s < k)
    (hs : P.run.Reach f s) (he : P.run.Reach f e) (hqEnd : q < e)
    (hq : MarkerSearch.FirstAfter {x | f x ≠ v x} (E.terminal.center s) q)
    (hIncoming : left.2 <+: piece f s k)
    (V : VetoPlan E.terminal f v s ((E.positions v).offset i) (E.contact f s) Z T i M₀ tol)
    (hRough : V.rough ≤ E.scales.tolerance)
    (hAdj : V.adjustmentMax ≤ E.adjustmentBounds)
    (hStd : ∀ n : ℕ, 0 < n →
      (data E.terminal f v s (E.contact f s)).base + (n : ℤ)*E.terminal.scale.restartLength + E.scales.G ≤ q →
      StandardHead E.terminal f v
        ((data E.terminal f v s (E.contact f s)).base + (n : ℤ)*E.terminal.scale.restartLength))
    (hLegal : ∀ n : ℕ, E.legal v (k+(n : ℤ)*E.padLength))
    (hShiftLo : -E.terminal.scale.width ≤ E.normalizeShift v i)
    (hShiftHi : E.normalizeShift v i ≤ E.terminal.scale.width)
    (hMarked : (E.positions v).row i = .marked →
      E.terminal.normalize v s-4*E.terminal.scale.width ≤ (data E.terminal f v s (E.contact f s)).base)
    (hMiddle : let base := (data E.terminal f v s (E.contact f s)).base
      q-base < E.terminal.scale.restartLength →
      ¬ TailTest E.terminal.scale ⟨(E.positions v).row i,(E.positions v).middle i,E.normalizeShift v i⟩ (q-base) →
      (E.positions v).middle i = true ∧ 65*E.terminal.scale.restartLength ≤ 100*(q-base) ∧
        q-base < E.terminal.scale.upper ((q-base)%E.terminal.scale.modulus) ∧
        ∃ b, E.terminal.scale.unmarkedEnd base q = some b)
    (hWide : Decodes E.scales E.terminal.clock E.terminal.badClock (E.positions v) (E.indices v)
      E.early k (wideObservation q E.adjustmentBounds) i)
    (hFollowing : ∀ t, t ≤ q → q-t ≤ E.scales.G → ¬ ShortAbsorb E.terminal f t → P.run.Reach f t →
      ∀ state : Space M × Memory M g K r, ∃ w, w ∈ E.send (state,[]) ∧
        w <+: piece f t e ∧ E.promiseMin ≤ w.length) :
    ∃ (b : ℤ) (right : J) (kind : Kind), s < b ∧ b ≤ e ∧ b+(right.2.length : ℤ)≤e ∧ promised E f e b right.2 ∧
      (b=e → right.2=[]) ∧ (kind=.nextSender → ¬ ShortAbsorb E.terminal f b) ∧
      (right.2 ≠ [] ↔ kind=.nextSender) ∧ (kind≠.nextSender → right.1.2 = none) ∧
      Nonempty (DeepCover E f s b left right (decide (b=e))) := by
  let A := E.terminal
  let base := (data A f v s (E.contact f s)).base
  let off := (E.positions v).offset i
  let G := E.scales.G
  let fields : Fields := ⟨(E.positions v).row i, (E.positions v).middle i, E.normalizeShift v i⟩
  have hK : k = base+off := hS.2.1
  have hN : 11*A.scale.width < A.scale.restartLength := by rw [show A=P.E from hTerm]; exact P.long
  have hπ := bounds.width_pos A
  have hsE : s < e := by omega
  have hs' : Boundaries A f 0 s := by rw [show A=P.E from hTerm]; exact hs
  have he' : Boundaries A f 0 e := by rw [show A=P.E from hTerm]; exact he
  have hGmax : G ≤ A.scale.restartLength := by
    have hM : off+G < A.scale.restartLength-11*A.scale.width := hMargin
    have ho : 0 ≤ off := hSmallOffset
    omega
  let next : ℤ → Prop := fun t => ¬ ShortAbsorb A f t ∧
    ∀ state : Space M × Memory M g K r, ∃ w, w ∈ E.send (state,[]) ∧
      w <+: piece f t e ∧ E.promiseMin ≤ w.length
  have hNext (n : ℕ) : let t := base+(n : ℤ)*A.scale.restartLength+A.scale.restartLength
      t≤q → q-t≤G → ¬ ShortAbsorb A f t → next t := by
    intro t ht hqG hShort
    have htEq : t = base+((n+1 : ℕ) : ℤ)*A.scale.restartLength := by
      dsimp only [t]; push_cast; ring
    have hReach := reaches_grid_before_mismatch bounds hS.2.2.2.1 hN hGmax hs' hq hStd (n+1)
      (Nat.succ_pos _) (htEq ▸ ht)
    have hRun : P.run.Reach f t := by change Boundaries P.E f 0 t; rw [← hTerm,htEq]; exact hReach
    exact ⟨hShort,hFollowing t ht hqG hShort hRun⟩
  have hRoom' : G ≤ q-(base+off) := by rw [← hK]; omega
  have hCen' : A.center s ≤ base+off := by rw [← hK]; exact hCenterCut
  have hLeg' (n : ℕ) : E.legal v (base+off+(n:ℤ)*E.padLength) := by rw [← hK]; exact hLegal n
  obtain ⟨n,hFit,hPads,kind,b,hStop⟩ := disagreement_coverage_with_padding bounds hS.2.2.2.1 hN
    he' hs' hq hqEnd (available := e) hG hSmallOffset hMargin hRoom' hCen'
    hStd hPadN hAux hLeg' fields hShiftLo next hNext hMiddle
  let l := k+(n : ℤ)*A.scale.restartLength
  have hNpos : 0 < A.scale.restartLength := by omega
  have hl : k ≤ l := le_add_of_nonneg_right (mul_nonneg (by positivity) hNpos.le)
  have hFit' : l+G ≤ q := by
    change G ≤ q-(base+off+(n : ℤ)*A.scale.restartLength) at hFit
    dsimp only [l]; omega
  have hStopFits : b ≤ e :=
    DeepDisagreementTrace.disagreement_stop_fits bounds hS.2.2.2.1 hN hG.le hGmax
      hSmallOffset hs' he' hsE hq hqEnd hCenter hStd fields rfl
      (fun h => hS.2.2.1.normalization (fun hm => h (hS.2.2.1.row.trans hm)))
      hShiftHi hMarked (by dsimp only [l] at hFit'; omega) hStop
  have hqL : MarkerSearch.FirstAfter {x | f x ≠ v x} l q :=
    ⟨hq.1,by omega,fun x hx hx' => hq.2.2 x hx ((hCenterCut.trans hl).trans hx')⟩
  have hNscale : E.scales.N = A.scale.restartLength := congrArg Scales.N hScales
  have hEll : E.scales.ell ∣ E.scales.N := by
    rw [hNscale, show E.scales.ell = A.scale.stride from congrArg Scales.ell hScales]
    exact V.width_stride.trans V.block_width
  have hClockN : A.clock A.scale.restartLength = 0 := hNscale ▸ hClock
  have hL : l = k+(n : ℤ)*E.scales.N := by rw [hNscale]
  have hPad' : E.Padding f k l := by
    unfold Tests.Padding
    simpa only [l,hK] using hPads
  have hLegal' : E.legal v l := by
    change E.legal v (k+(n : ℤ)*A.scale.restartLength)
    rw [hPadN]
    exact hLegal n
  have hOffMax : off<A.scale.restartLength := by
    have h := (show off+G < A.scale.restartLength-11*A.scale.width from hMargin)
    have hG₀ : 0 ≤ G := hG.le
    omega
  have hLeftRight : s<b := by
    have hp := DeepBounds.stop_is_ahead bounds fields hOffMax
      (fun x hx => by obtain rfl := Option.some.inj hx.symm; dsimp only [l] at hFit'; omega) hStop
    change base+(n:ℤ)*A.scale.restartLength+off<b at hp
    dsimp only [l] at hl
    omega
  have hChoose : ∃ p : List α, (kind = .nextSender ↔ p ≠ []) ∧ Realizes p b f ∧
      promised E f e b p ∧ (b=e → p=[]) ∧ q < b+p.length ∧ b+(p.length:ℤ)≤e ∧
      (kind=.nextSender → ¬ ShortAbsorb A f b) ∧
      (p ≠ [] → p.length = E.promiseMin ∧
        ∃ w ∈ E.send ((P.deepResult E B tag i f v l b kind p).1,[]), p <+: w) := by
    by_cases ht : kind = .nextSender
    · have hNextFields : q-b≤G ∧ b≤q ∧ next b := by
        subst kind
        cases hStop with
        | nextSender hlo hhi hShort hFound =>
          exact ⟨hShort,by omega,hFound⟩
      obtain ⟨hShort,hb,hFound⟩ := hNextFields
      let p := (piece f b e).take E.promiseMin
      have hp : p <+: piece f b e := List.take_prefix ..
      obtain ⟨w,hw,hPref,hSize⟩ := hFound.2 (P.deepResult E B tag i f v l b kind p).1
      have hLen : p.length = E.promiseMin := by
        simp only [p,List.length_take,min_eq_left (hSize.trans hPref.length_le)]
      have hNpos : 0 < A.adjustLength :=
        (pow_pos (by have := A.searches.d_ge; omega : 0 < A.searches.d) 2).trans_le A.adjustMin
      change 0 < E.terminal.adjustLength at hNpos
      change q-b ≤ E.scales.G at hShort
      have hNonempty : p ≠ [] := by intro hf; rw [hf,List.length_nil] at hLen; omega
      have hLoc := length_piece (f := f) hStopFits
      have hP := hp.length_le
      have hr := (DeepLanguage.Tests.realizes_interval f hStopFits).prefix hp
      refine ⟨p,⟨fun _ => hNonempty,fun _ => ht⟩,hr,.inr ⟨hLen,hp⟩,?_,?_,?_,?_,?_⟩
      · intro hb'
        omega
      · omega
      · omega
      · exact fun _ => hFound.1
      · exact fun _ => ⟨hLen,w,hw,List.prefix_of_prefix_length_le hp hPref (hLen ▸ hSize)⟩
    · have hb : q < b := by
        cases hStop with
        | tail hRange _ =>
          have hPi : 0 < E.terminal.scale.width := hπ
          unfold tailEnd
          split <;> omega
        | middle _ _ _ he => exact DeepBounds.unmarked_endpoint_after bounds he
        | absorb _ _ he _ _ => exact he
        | nextSender => exact (ht rfl).elim
      exact ⟨[],by simp [ht],by intro i; exact Fin.elim0 i,.inl rfl,fun _ => rfl,by simpa using hb,
        by simpa using hStopFits,fun h => (ht h).elim,by simp⟩
  obtain ⟨p,hKind,hP,hProm,hEmpty,hQAvail,hAvail,hNotAbs,hPromise⟩ := hChoose
  have ha0 := V.anchor q
  have hAnchor : 0 ≤ A.adjustedAnchor f v q-q ∧ A.adjustedAnchor f v q-q ≤ E.adjustmentBounds :=
    ⟨sub_nonneg.mpr ha0.2,(abs_le.mp ha0.1).2.trans hAdj⟩
  let O := observe A f v l (b+p.length) E.adjustmentBounds
  have hMismatch : O.mismatch = some q := by
    change mismatch f v l (b+p.length) = some q
    rw [DeepCross.first_mismatch_from_disagreement hqL,ite_eq_left hQAvail]
  have hPos : O.position = q := by simp only [Observation.position,hMismatch,Option.getD_some]
  have hMem : A.adjustedAnchor f v q ∈ O.anchors :=
    true_adjusted_anchor_in_observation hMismatch hAnchor
  have hTrue := DeepKeepGrid.grid_retains_index bounds (E.positions v) i G E.scales.tolerance hS.2.2.2.1
    hN hRoom V.base_upper hS.2.2.1.clock V.clock_kernel V.norm_clock V.block_width V.width_stride hClockN
    V.base_rough (V.rough_room.trans hRough) (by have := V.rough_room; have := V.base_nonnegative; omega)
    V.missing he' hs' hsE hq (by omega : base≤q) hqEnd hCenter hStd hPos hMem
  have hRetain : Retains E.scales A.clock A.badClock (E.positions v) k O i := by rw [hK,hScales]; exact hTrue
  have H := P.deepCover_disagreement E B tag (mode := decide (b=e)) hPayload bounds hN hNscale hEll
    hClock hSmallOffset hOffMax hLimit n hsk hl hL hS hPad' hKind hLegal' hG.le hFit' hqL
    hQAvail hAnchor hWide hRetain hStop hIncoming hP hPromise
  have hNone (hn : kind ≠ .nextSender) :
      (P.deepResult E B tag i f v l b kind p).1.2 = none := by
    change P.recordOut (tag i) f v l b kind = none
    simp only [recordOut,ite_eq_right hn]
  exact ⟨b,P.deepResult E B tag i f v l b kind p,kind,hLeftRight,hStopFits,hAvail,hProm,hEmpty,hNotAbs,
    hKind.symm,hNone,H⟩

end StarHeight.EarlyPlan.Program
