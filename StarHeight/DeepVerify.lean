module

public import StarHeight.DeepLaw
public import StarHeight.DeepVetoPlan

@[expose] public section

namespace StarHeight.EarlyPlan.Program

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint EpisodeDeep
open DeepLanguage DeepHead DeepFilter DeepStop DeepTracking DeepPhysical DeepCross DeepPhysicalSeparation EarlyState DeepReceiver
open scoped Computability

variable {α W M ι : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N : ℕ}
variable (P : Program α W M g K r d N)
variable (E : Tests α W ι (Space M × Memory M g K r) (Space M))
variable {f : ℤ → α} {e s b : ℤ} {x : Space M} {promise : ℤ → List α → Prop}
variable {left right : EarlyPlan.Join α M g K r} {final : Bool}

/-- A physically read factor after identifying its transmitted phase,
decoded index and canonical stopping boundary. -/
structure DeepVerified (e : ℤ) (F : DeepFactor E f s b left right final) where
  blocks : ℕ
  cut : F.receivingCut = F.sendingCut + (blocks : ℤ) * E.terminal.scale.restartLength
  continuation : AgreesOn f F.senderPhase (E.terminal.center s) F.receivingCut
  phase : F.receiverPhase = F.senderPhase
  index : F.receiverIndex = F.senderIndex
  stop : Stops E.terminal f
    ⟨(E.positions F.senderPhase).row F.senderIndex,
      (E.positions F.senderPhase).middle F.senderIndex, E.normalizeShift F.senderPhase F.senderIndex⟩
    ((data E.terminal f F.senderPhase s (E.contact f s)).base + (blocks : ℤ)*E.terminal.scale.restartLength)
    E.scales.G (b + right.2.length) (fun z => z = b ∧ right.2 ≠ [])
    (observe E.terminal f F.senderPhase F.receivingCut (b + right.2.length) E.adjustmentBounds).mismatch
    F.kind b
  reachable : P.run.Reach f b
  clear : P.clear f e b

private theorem none_stop {A : Parameters α W} {base G available : ℤ} {next : ℤ → Prop}
    {F : Fields} {kind : Kind} {b : ℤ}
    (H : Stops A f F base G available next none kind b) :
    kind = .noDisagreement ∧ b = available := by
  cases H
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 2000000 in
theorem verify_deep_factor {J : Finset ι} {T : Positions ι} {M₀ : ℕ} {D : ℤ}
    (F : DeepFactor E f s b left right final) (L : E.Local)
    (hTerm : E.terminal = P.E) (hPadN : E.terminal.scale.restartLength = E.padLength)
    (hG : 0 ≤ E.scales.G) (hGap : E.scales.G < E.terminal.scale.restartLength - 20*E.terminal.scale.width)
    (hFit : 2 * (E.terminal.adjustLength : ℤ) ≤ E.scales.G)
    (hK : 0 ≤ E.adjustmentBounds)
    (hCov : ∀ u : ℤ → α, ∀ t, E.legal u t ↔ E.legal (fun i => u (i + t)) 0)
    (hWhole : P.run.Reach f e) (hStart : P.run.Reach f s) (hClear : P.clear f e s)
    (hAvailable : b + (right.2.length : ℤ) ≤ e)
    (hEnd : final = true → b = e ∧ right.2 = [])
    (W : MatchPlan E.terminal f F.senderPhase s F.sendingCut ((E.positions F.senderPhase).offset F.senderIndex)
      E.scales.G (data E.terminal f F.senderPhase s (E.contact f s)).base E.legal)
    (V : VetoPlan E.terminal f F.senderPhase s ((E.positions F.senderPhase).offset F.senderIndex)
      (E.contact f s) J T F.senderIndex M₀ D)
    (hScales : E.scales = ⟨E.terminal.scale.restartLength, E.terminal.scale.stride, E.scales.G,
      E.scales.tolerance, E.terminal.lag⟩)
    (hRough : V.rough ≤ E.scales.tolerance)
    (hClock : E.terminal.clock E.scales.N = 0)
    (hRoom : 21 * E.terminal.scale.width ≤ E.scales.G)
    (hHead : E.terminal.center s - s ≤ E.scales.G)
    (hAnchor : V.adjustmentMax ≤ E.adjustmentBounds)
    (hShift : E.normalizeShift F.senderPhase F.senderIndex ≤ E.terminal.scale.width)
    (hMarked : (E.positions F.senderPhase).row F.senderIndex = .marked →
      E.terminal.normalize F.senderPhase s - 4*E.terminal.scale.width ≤
        (data E.terminal f F.senderPhase s (E.contact f s)).base) :
    Nonempty (DeepVerified P E e F) := by
  let A := E.terminal
  have hA : A = P.E := hTerm
  let theBounds := L.bounds
  let v := F.senderPhase
  let i := F.senderIndex
  let p := (E.positions v).offset i
  let G := E.scales.G
  let base := (data A f v s (E.contact f s)).base
  let k := F.sendingCut
  let l := F.receivingCut
  let available := b + (right.2.length : ℤ)
  have hLong : 11 * A.scale.width < A.scale.restartLength := by
    change 11 * E.terminal.scale.width < E.terminal.scale.restartLength
    rw [hTerm]
    exact P.long
  have hStart' : Boundaries A f 0 s := by dsimp only [A]; rw [hTerm]; exact hStart
  have hWhole' : Boundaries A f 0 e := by dsimp only [A]; rw [hTerm]; exact hWhole
  have hWidth := theBounds.width_pos A
  have hse : s < e := by
    have := F.first
    have := F.padding
    have := F.last
    omega
  have hle : l ≤ e := by have := F.last; omega
  have hS := F.send.2.2.2.1
  have hCut : k = base + p := F.send.2.1
  have hFit' : 2 * (A.adjustLength : ℤ) ≤ (E.padLength : ℤ) := by
    change 2 * (E.terminal.adjustLength : ℤ) ≤ (E.padLength : ℤ)
    have hπ := L.bounds.width_pos E.terminal
    omega
  obtain ⟨j, hKpos, hPrefix⟩ := DeepMatching.matching_padding theBounds hS hLong hStart' hWhole'
    hse F.padding hle hCut W.center W.head_room hG W.offset_room hPadN hFit' hCov F.pads
    W.standard W.first W.later
  have hEpos : l = base + (j : ℤ) * A.scale.restartLength + p := by
    change l = k + (j : ℤ) * A.scale.restartLength at hKpos
    omega
  have hPhase := DeepMatching.phase_at_cut theBounds hS hLong hStart' hWhole' hse hCut
    W.center W.head_room hG W.offset_room W.standard W.first W.later j F.receive.1.period
    (by rwa [← hKpos]) (by rw [← hKpos]; exact F.receive.1.legal_phase)
    (by rw [← hKpos]
        exact fun z hz hz' => F.receive.1.continuation z hz (by change z < l + G; omega))
    (by rw [← hKpos]; have := F.receive.1.visible; change l + G ≤ available at this; omega)
  let O := observe A f v l available E.adjustmentBounds
  let fields : Fields := ⟨(E.positions v).row i, (E.positions v).middle i, E.normalizeShift v i⟩
  have hRead : DeepReceiver.Read A (E.positions v) E.scales (E.indices v) E.early E.adjustmentBounds
      (E.normalizeShift v) E.legal (fun z => z = b ∧ right.2 ≠ []) f v l available final F.receiverIndex F.kind b := by
    have hr := F.receive.1
    rw [hPhase] at hr
    exact hr
  have hi : i ∈ E.indices v := F.send.1
  have hScaleN : E.scales.N = A.scale.restartLength := congrArg Scales.N hScales
  have hScaleEll : E.scales.ell = A.scale.stride := congrArg Scales.ell hScales
  have hEll : E.scales.ell ∣ E.scales.N := by
    rw [hScaleN, hScaleEll]
    exact V.width_stride.trans V.block_width
  have hR : l = base + p + (j : ℤ) * E.scales.N := by
    rw [hScaleN]
    exact hCut ▸ hKpos
  have hContinue (n : ℕ) (hn : 0 < n) {last : ℤ}
      (hPure : AgreesOn f v (A.center s) last) (h : base + (n : ℤ) * A.scale.restartLength + G ≤ last) :
      StandardHead A f v (base + (n : ℤ) * A.scale.restartLength) :=
    W.standard n hn (fun z hz hz' => hPure z hz (hz'.trans_le h))
  have hCenterL : A.center s ≤ l := W.center.trans F.padding
  have hP : 0 ≤ p := hG.trans W.offset_room
  have hGmax : G ≤ A.scale.restartLength := by
    change E.scales.G ≤ E.terminal.scale.restartLength
    have hπ := L.bounds.width_pos E.terminal
    omega
  have hGstop : G ≤ A.scale.stop := by
    change E.scales.G ≤ E.terminal.scale.stop
    unfold Scale.stop
    have hπ := L.bounds.width_pos E.terminal
    omega
  cases hm : mismatch f v (A.center s) e with
  | none =>
    have hPure := first_mismatch_before hm
    have hO : O.mismatch = none :=
      mismatch_none_of_agrees (fun z hz hz' => hPure z (hCenterL.trans hz) (hz'.trans_le hAvailable))
    have hMode : final = true := by
      have hp := hRead.stopped
      change Stops _ _ _ _ _ _ _ O.mismatch _ _ at hp
      rw [hO] at hp
      exact hRead.actual_end (none_stop hp).1
    obtain ⟨hEnd', hNil⟩ := hEnd hMode
    have hAvail : available = e := by simp [available,hNil,hEnd']
    have hWholeFrom : Boundaries A f s e := hWhole'.drop_prefix theBounds hLong hStart' hse.le
    obtain ⟨n, hn, hGrid⟩ := grid_at_wordEnd_horizon theBounds hS hLong hWholeFrom hse hPure
      (fun n hn h => hContinue n hn hPure ((add_le_add_right hGstop _).trans h))
    have hPos : O.position = e := by unfold Observation.position; rw [hO]; exact hAvail
    have hLongAdj : 0 < A.adjustLength :=
      (pow_pos (by have := A.searches.d_ge; omega : 0 < A.searches.d) 2).trans_le A.adjustMin
    have hAnc : e ∈ O.anchors := by
      have hMismatch : mismatch f v l available = none := hO
      have hh : ¬ e + A.adjustLength ≤ e := by omega
      unfold O observe
      dsimp only
      rw [hMismatch, hAvail]
      simp only [Option.getD_none, ite_eq_right hh, Finset.mem_Icc]
      exact ⟨le_rfl, by omega⟩
    have hTrue : Retains E.scales A.clock A.badClock (E.positions v) (base + p) O i := by
      apply retains_near hAnc
      rw [hPos,hScaleN]
      refine ⟨n, ?_⟩
      have hEq : e - (base + p) + p - (n : ℤ) * A.scale.restartLength = 0 := by
        change e = base + (n : ℤ) * A.scale.restartLength at hGrid
        omega
      rwa [hEq,abs_zero]
    obtain ⟨hIndex,hStop⟩ := receiver_reconstructs hRead hi hEll hClock hR hTrue
    change Stops A f fields (base + (j : ℤ)*E.scales.N) G available
      (fun z => z = b ∧ right.2 ≠ []) O.mismatch F.kind b at hStop
    rw [hScaleN] at hStop
    have hStop' : Stops A f fields (base + (j : ℤ) * A.scale.restartLength) G e
        (fun z => z=b ∧ right.2≠[]) none .noDisagreement b := by
      rw [← hAvail, ← hO]
      have hKind : F.kind = .noDisagreement := by
        have hh := hStop
        rw [hO] at hh
        exact (none_stop hh).1
      rwa [← hKind]
    have hStd (n : ℕ) (hn : 0 < n) (hnj : n ≤ j) : StandardHead A f v
        (base + (n : ℤ) * A.scale.restartLength) := by
      apply hContinue n hn hPure
      have hh := mul_le_mul_of_nonneg_right (show (n : ℤ) ≤ j by omega) (by omega :
        0 ≤ A.scale.restartLength)
      have he := F.receive.1.visible
      change l + G ≤ available at he
      rw [hAvail] at he
      omega
    dsimp only [base, A] at hStop' hStd
    have hDone := P.deep_end_clears (hTerm ▸ hS) hStart hClear hse.le (hA ▸ hPure)
      j fields (hTerm ▸ hStop') (hTerm ▸ hStd)
    exact ⟨⟨j,hKpos,hPrefix,hPhase,hIndex,hStop,hEnd'.symm ▸ hWhole,hEnd'.symm ▸ hDone.2⟩⟩
  | some q =>
    obtain ⟨hq,hqEnd⟩ := mismatch_found hm
    have hQ := DeepJoin.firstAfter_cut hq hCenterL hPrefix
    have hO : O.mismatch = some q := read_disagreement_present hRead hQ (fun h => by
      obtain ⟨he,hNil⟩ := hEnd h
      simpa only [available, hNil, List.length_nil, Nat.cast_zero, add_zero, he] using hqEnd)
    have hPos : O.position = q := by simp only [Observation.position,hO,Option.getD_some]
    have hAB := V.anchor q
    have hAnc : A.adjustedAnchor f v q ∈ O.anchors := true_adjusted_anchor_in_observation hO
      ⟨sub_nonneg.mpr hAB.2, (abs_le.mp hAB.1).2.trans hAnchor⟩
    have hStd (n : ℕ) (hn : 0 < n) (h : base + (n : ℤ)*A.scale.restartLength + G ≤ q) :
        StandardHead A f v (base + (n : ℤ)*A.scale.restartLength) :=
      hContinue n hn (agrees_before_first hq) h
    have hBase : base ≤ q := by
      have hh : l ≤ q := hQ.2.1
      have hz : 0 ≤ (j : ℤ) * A.scale.restartLength := mul_nonneg (by positivity)
        (by have hπ := theBounds.width_pos A; omega)
      omega
    have hTrue := DeepKeepGrid.grid_retains_index theBounds (E.positions v) i G E.scales.tolerance
      hS hLong hRoom V.base_upper F.send.2.2.1.clock V.clock_kernel V.norm_clock
      V.block_width V.width_stride (by rwa [← hScaleN]) V.base_rough (V.rough_room.trans hRough)
      (by have := V.rough_room; have := V.base_nonnegative; omega) V.missing hWhole' hStart' hse
      hq hBase hqEnd hHead hStd hPos hAnc
    have hT : Retains E.scales A.clock A.badClock (E.positions v) (base + p) O i := by
      rw [hScales]
      exact hTrue
    obtain ⟨hIndex,hStop⟩ := receiver_reconstructs hRead hi hEll hClock hR hT
    change Stops A f fields (base + (j : ℤ)*E.scales.N) G available
      (fun z => z = b ∧ right.2 ≠ []) O.mismatch F.kind b at hStop
    rw [hScaleN] at hStop
    have hSome := hStop
    rw [hO] at hSome
    have hRoom' : base + (j : ℤ) * A.scale.restartLength + p + G ≤ q := by
      have hqVisible := hRead.visible
      by_contra! hh
      exact hQ.1 (hRead.continuation q hQ.2.1 (by omega))
    have hDataRow : fields.row = (data A f v s (E.contact f s)).row := F.send.2.2.1.row
    have hDataShift (h : fields.row ≠ .marked) :
        fields.normalizedShift = (data A f v s (E.contact f s)).base - A.normalize v s :=
      F.send.2.2.1.normalization (fun h' => h (hDataRow.trans h'))
    dsimp only [base,A] at hSome hStd hRoom' hDataRow hDataShift
    have hDone := P.deep_stop_clears (v := v) (contact := E.contact f s) (hTerm ▸ hS)
      hG (hTerm ▸ hGap) hP hWhole hStart hse
      (F.first.le.trans (F.padding.trans F.last)) hClear (hA ▸ hq) hqEnd (hTerm ▸ hHead)
      (hTerm ▸ hStd) fields (hTerm ▸ hDataRow) rfl
      (hTerm ▸ hDataShift) (hTerm ▸ hShift) (hTerm ▸ hMarked) j (hTerm ▸ hRoom') (hTerm ▸ hSome)
    exact ⟨⟨j,hKpos,hPrefix,hPhase,hIndex,hStop,hDone.1,hDone.2⟩⟩

end StarHeight.EarlyPlan.Program
