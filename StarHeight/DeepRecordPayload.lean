module

public import StarHeight.Delivery
public import StarHeight.DeepVerify
public import StarHeight.DeepOverrun

@[expose] public section

namespace StarHeight.EarlyPlan.Program

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers EarlyState
open DeepCross DeepHead DeepStop DeepLanguage DeepTracking
open EpisodeTerminal EpisodeTerminal.Parameters
open scoped Classical

variable {α W M X ι : Type*} [AddCommGroup W] [Monoid M] [Fintype M]
variable {g K r d N h : ℕ} (P : Program α W M g K r d N)
variable (E : Tests α W ι (Space M × Memory M g K r) (Space M))
variable {B : Mail α W M X g K r d N h P} {tag : ι → Message M X g K r h}
variable {f v : ℤ → α} {s b : ℤ} {x : Space M}
variable {left right : EarlyPlan.Join α M g K r} {final : Bool}


theorem dispatched_at_factor {e : ℤ} (F : DeepFactor E f s b left right final)
    (hPayload : E.payload = P.payload B tag (fun v i => (E.positions v).offset i))
    (hPivot : P.pivot f F.senderPhase s = (data E.terminal f F.senderPhase s (E.contact f s)).base)
    (hState : left.1.1 = P.run.state f e x s) (hMem : left.1.2 = P.run.record f s) :
    P.dispatch B (tag F.senderIndex) f F.senderPhase s F.sendingCut
      (P.run.state f e x s, P.run.record f s) := by
  have h := F.send.2.2.2.2
  rw [hPayload] at h
  change P.dispatch B (tag F.senderIndex) f F.senderPhase s
    (P.pivot f F.senderPhase s + (E.positions F.senderPhase).offset F.senderIndex) left.1 at h
  rw [hPivot, ← F.send.2.1] at h
  rw [← hState, ← hMem]
  exact h

theorem received_at_factor {e : ℤ} {F : DeepFactor E f s b left right final}
    (H : DeepVerified P E e F)
    (hPayload : E.payload = P.payload B tag (fun v i => (E.positions v).offset i)) :
    P.arrival B (tag F.senderIndex) f F.senderPhase F.receivingCut
      ((data E.terminal f F.senderPhase s (E.contact f s)).base + (H.blocks : ℤ)*E.terminal.scale.restartLength)
      b F.kind right.1 := by
  have h := F.receive.2.2
  rw [hPayload] at h
  change P.arrival B (tag F.receiverIndex) f F.receiverPhase F.receivingCut
    (F.receivingCut - (E.positions F.receiverPhase).offset F.receiverIndex) b F.kind right.1 at h
  rw [H.phase, H.index, H.cut, F.send.2.1] at h
  have hBase : (data E.terminal f F.senderPhase s (E.contact f s)).base +
      (E.positions F.senderPhase).offset F.senderIndex + (H.blocks : ℤ)*E.terminal.scale.restartLength -
      (E.positions F.senderPhase).offset F.senderIndex =
      (data E.terminal f F.senderPhase s (E.contact f s)).base + (H.blocks : ℤ)*E.terminal.scale.restartLength :=
    by ring
  rwa [hBase, ← F.send.2.1, ← H.cut] at h

theorem sent_record_eq (F : DeepFactor E f s b left right final)
    (hPayload : E.payload = P.payload B tag (fun v i => (E.positions v).offset i))
    (hPivot : P.pivot f F.senderPhase s = (data E.terminal f F.senderPhase s (E.contact f s)).base)
    (hMem : left.1.2 = P.run.record f s) :
    (tag F.senderIndex).record = P.deepRecord f F.senderPhase s F.sendingCut (P.run.record f s) := by
  have h := F.send.2.2.2.2
  rw [hPayload] at h
  change P.dispatch B (tag F.senderIndex) f F.senderPhase s
    (P.pivot f F.senderPhase s + (E.positions F.senderPhase).offset F.senderIndex) left.1 at h
  rw [hPivot, ← F.send.2.1] at h
  exact h.2.2.1.trans (congrArg (P.deepRecord f F.senderPhase s F.sendingCut) hMem)

theorem received_record_eq {e : ℤ} {F : DeepFactor E f s b left right final}
    (H : DeepVerified P E e F)
    (hPayload : E.payload = P.payload B tag (fun v i => (E.positions v).offset i)) :
    right.1.2 = P.recordOut (tag F.senderIndex) f F.senderPhase F.receivingCut b F.kind := by
  have h := F.receive.2.2
  rw [hPayload] at h
  change P.arrival B (tag F.receiverIndex) f F.receiverPhase F.receivingCut
    (F.receivingCut - (E.positions F.receiverPhase).offset F.receiverIndex) b F.kind right.1 at h
  rw [H.phase, H.index] at h
  exact h.2

theorem moveRecord_at_grid_small {l k : ℤ} {d' : ℕ}
    (m : Message M X g K r h) (hMem : m.record = P.deepRecord f v s k (P.run.record f s))
    (j : ℕ) (hd : d ≤ d') (hSmall : ShortPeriod d v)
    (hReach : ∀ i : ℕ, i ≤ j → P.run.Reach f (s + (i : ℤ)*N))
    (hNext : ∀ i : ℕ, i ≤ j → let t := s + (i : ℤ)*N; P.run.next f t = t+N)
    (hsl : s ≤ l) (hLeft : (d' : ℤ)^2 ≤ k-l) (hRight : (d' : ℤ)^2 ≤ s+N-k)
    (hWindow : (d' : ℤ)^2 ≤ N-P.I)
    (hMargin : l ≤ k - Fintype.card M * (d : ℤ) ∧ s + P.I ≤ k - Fintype.card M * (d : ℤ))
    (hAgree : AgreesOn f v l (s+((j+1 : ℕ) : ℤ)*N)) :
    let b := s + ((j + 1 : ℕ) : ℤ)*N
    let cut := k + (j*N : ℕ)
    P.moveRecord m f v cut b = P.run.record f b := by
  simp only [moveRecord,hMem]
  exact (P.deep_record_next_small j hd hSmall hReach hNext hsl hLeft hRight hWindow hMargin hAgree).symm

theorem moveRecord_at_grid_noSlot {k cut : ℤ} (m : Message M X g K r h)
    (hMem : m.record = P.deepRecord f v s k (P.run.record f s))
    (hNone : P.deepSlots f v s k = ∅) (hBoundary : P.run.record f b = none) :
    P.moveRecord m f v cut b = P.run.record f b := by
  rw [moveRecord, hMem, P.deepRecord_of_noSlot hNone, hBoundary]
  rfl

/-- The requested record is committed only at an interior boundary. At a
short overrun the receiver returns the record already checked through the
new prefix. When the disagreement is consumed, the final record clears. -/
theorem deep_record_commit {e : ℤ} {F : DeepFactor E f s b left right final}
    (H : DeepVerified P E e F)
    (hPayload : E.payload = P.payload B tag (fun v i => (E.positions v).offset i))
    (hNext : F.kind = .nextSender →
      P.moveRecord (tag F.senderIndex) f F.senderPhase F.receivingCut b = P.run.record f b)
    (hEnd : F.kind ≠ .nextSender → P.run.record f b = none) :
    right.1.2 = P.run.record f b := by
  rw [P.received_record_eq E H hPayload]
  by_cases hKind : F.kind = .nextSender
  · rw [recordOut, ite_eq_left hKind]
    exact hNext hKind
  · rw [recordOut, ite_eq_right hKind, hEnd hKind]


/-- The record before an absorption and the record at a short stopping join
are the same calculation at the actual next restart origin. -/
theorem moveRecord_of_overrun_small {k q e₀ : ℤ} {d' : ℕ}
    {offset I : ℤ} {Δ : Set ℤ} {legal : (ℤ → α) → ℤ → Prop} {contact : Option ℤ} {mid : Bool}
    (S : Sender P.E f v legal Δ I s offset contact mid)
    (hBase : (data P.E f v s contact).base = s)
    (m : Message M X g K r h) (hMem : m.record = P.deepRecord f v s k (P.run.record f s))
    {G : ℤ} (hG : G ≤ P.E.scale.restartLength)
    (hStart : P.run.Reach f s)
    (hq : MarkerSearch.FirstAfter {z | f z ≠ v z} (P.E.center s) q)
    (hStd : ∀ j : ℕ, 0 < j →
      (data P.E f v s contact).base + (j : ℤ) * P.E.scale.restartLength + G ≤ q →
      StandardHead P.E f v ((data P.E f v s contact).base + (j : ℤ) * P.E.scale.restartLength))
    (j : ℕ) (F : Fields) {next : ℤ → Prop} {kind : Kind}
    (hStop : Stops P.E f F ((data P.E f v s contact).base + (j : ℤ) * P.E.scale.restartLength)
      G e₀ next (some q) kind b)
    (hKind : kind = .absorb ∨ kind = .nextSender)
    (hd : d ≤ d') (hSmall : ShortPeriod d v)
    (hsl : s ≤ P.E.center s) (hLeft : (d' : ℤ)^2 ≤ k-P.E.center s)
    (hRight : (d' : ℤ)^2 ≤ s+N-k) (hWindow : (d' : ℤ)^2 ≤ N-P.I)
    (hMargin : P.E.center s ≤ k - Fintype.card M * (d : ℤ) ∧
      s + P.I ≤ k - Fintype.card M * (d : ℤ)) :
    let pivot := (data P.E f v s contact).base + ((j + 1 : ℕ) : ℤ)*P.E.scale.restartLength
    let cut := k + (j : ℤ)*P.E.scale.restartLength
    P.moveRecord m f v cut pivot = P.run.record f pivot := by
  have hLen : P.E.scale.restartLength = N := P.length
  obtain ⟨_, hPure, hGrid⟩ := DeepDisagreementTrace.overrun_grid (A := P.E) P.geometry.bounds S P.long
    hG hStart hq hStd F hStop hKind
  dsimp only at hPure hGrid ⊢
  rw [hBase, hLen] at hPure hGrid ⊢
  have hAt (i : ℕ) (hi : i ≤ j+1) : boundaryAt P.E f s i = s + (i : ℤ)*N := by
    cases i
    · simp only [boundaryAt_zero, Nat.cast_zero, zero_mul, add_zero]
    · exact (hGrid _ (Nat.succ_pos _) hi).1
  have hReach (i : ℕ) (hi : i ≤ j) : P.run.Reach f (s+(i : ℤ)*N) := by
    cases i
    · simpa only [Nat.cast_zero, zero_mul, add_zero] using hStart
    · exact (hGrid _ (Nat.succ_pos _) (by omega)).2
  have hNext (i : ℕ) (hi : i ≤ j) : let t := s + (i : ℤ)*N; P.run.next f t = t+N := by
    dsimp only
    have he := hAt (i+1) (by omega)
    rw [boundaryAt_succ, hAt i (by omega)] at he
    change P.run.next f (s + (i : ℤ)*N) = s + ((i+1 : ℕ) : ℤ)*N at he
    rw [he]
    push_cast
    ring
  simpa only [Nat.cast_mul] using P.moveRecord_at_grid_small m hMem j hd hSmall hReach hNext
    hsl hLeft hRight hWindow hMargin hPure


theorem moveRecord_of_overrun_large {k q e₀ : ℤ}
    {offset I : ℤ} {Δ : Set ℤ} {legal : (ℤ → α) → ℤ → Prop} {contact : Option ℤ} {mid : Bool}
    (S : Sender P.E f v legal Δ I s offset contact mid)
    (m : Message M X g K r h) (hMem : m.record = P.deepRecord f v s k (P.run.record f s))
    {G : ℤ} (hG : G ≤ P.E.scale.restartLength)
    (hStart : P.run.Reach f s)
    (hq : MarkerSearch.FirstAfter {z | f z ≠ v z} (P.E.center s) q)
    (hStd : ∀ j : ℕ, 0 < j →
      (data P.E f v s contact).base + (j : ℤ) * P.E.scale.restartLength + G ≤ q →
      StandardHead P.E f v ((data P.E f v s contact).base + (j : ℤ) * P.E.scale.restartLength))
    (j : ℕ) (F : Fields) {next : ℤ → Prop} {kind : Kind}
    (hStop : Stops P.E f F ((data P.E f v s contact).base + (j : ℤ) * P.E.scale.restartLength)
      G e₀ next (some q) kind b)
    (hKind : kind = .absorb ∨ kind = .nextSender)
    (hd : d ≤ P.E.searches.d) (hLarge : ¬ ShortPeriod d v)
    (hLeft : P.E.center s ≤ k)
    (hSeed : k + (P.E.searches.d : ℤ)^2 ≤ (data P.E f v s contact).base + P.E.scale.restartLength)
    (hRight : let t := if j=0 then s else (data P.E f v s contact).base + (j : ℤ)*P.E.scale.restartLength
      t+P.I ≤ k + (j:ℤ)*P.E.scale.restartLength ∧
      k + (j:ℤ)*P.E.scale.restartLength + (P.E.searches.d : ℤ)^2 ≤ t + N) :
    let pivot := (data P.E f v s contact).base + ((j + 1 : ℕ) : ℤ)*P.E.scale.restartLength
    let cut := k + (j : ℤ)*P.E.scale.restartLength
    P.moveRecord m f v cut pivot = P.run.record f pivot := by
  let t := if j=0 then s else (data P.E f v s contact).base + (j : ℤ)*P.E.scale.restartLength
  let cut := k + (j : ℤ)*P.E.scale.restartLength
  let pivot := (data P.E f v s contact).base + ((j + 1 : ℕ) : ℤ)*P.E.scale.restartLength
  have hLen : P.E.scale.restartLength = N := P.length
  obtain ⟨_, hPure, hGrid⟩ := DeepDisagreementTrace.overrun_grid (A := P.E) P.geometry.bounds S P.long
    hG hStart hq hStd F hStop hKind
  dsimp only at hPure hGrid ⊢
  have hAt : boundaryAt P.E f s j = t ∧ P.run.Reach f t := by
    by_cases hj : j = 0
    · subst j
      exact ⟨boundaryAt_zero _ _ _, hStart⟩
    · have H := hGrid j (Nat.pos_of_ne_zero hj) (by omega)
      change boundaryAt P.E f s j = t ∧ Boundaries P.E f 0 t
      simpa only [t,ite_eq_right hj] using H
  have hNext : P.run.next f t = pivot := by
    have he := (hGrid (j+1) (by omega) le_rfl).1
    rw [boundaryAt_succ,hAt.1] at he
    exact he
  have hAgree : AgreesOn f v cut (cut + (P.E.searches.d : ℤ)^2) := by
    have hπ : 0 < P.E.scale.width := (show P.E.Bounds from P.geometry.bounds).width_pos _
    have hn : 0 ≤ P.E.scale.restartLength := by have := P.long; omega
    have hh := mul_nonneg (show (0 : ℤ) ≤ j by positivity) hn
    intro z hz hz'
    apply hPure z
    · dsimp only [cut] at hz; omega
    · dsimp only [cut] at hz'
      push_cast
      rw [add_mul,one_mul]
      omega
  have hBoundary : P.run.record f pivot = none := by
    rw [← hNext]
    exact P.record_empty_of_no_deepSlot hAt.2 hd (P.E.seed_spec.mp S.seed).1 hRight.1
      (by have := hRight.2; omega) hAgree (by simp only [deepSlots, ite_eq_right hLarge])
  exact P.moveRecord_at_grid_noSlot m hMem (by simp only [deepSlots, ite_eq_right hLarge]) hBoundary


theorem moveRecord_of_overrun_empty_small {k q e₀ : ℤ}
    {offset I : ℤ} {Δ : Set ℤ} {legal : (ℤ → α) → ℤ → Prop} {contact : Option ℤ} {mid : Bool}
    (S : Sender P.E f v legal Δ I s offset contact mid)
    (m : Message M X g K r h) (hMem : m.record = P.deepRecord f v s k (P.run.record f s))
    {G : ℤ} (hG : G ≤ P.E.scale.restartLength)
    (hStart : P.run.Reach f s)
    (hq : MarkerSearch.FirstAfter {z | f z ≠ v z} (P.E.center s) q)
    (hStd : ∀ j : ℕ, 0 < j →
      (data P.E f v s contact).base + (j : ℤ) * P.E.scale.restartLength + G ≤ q →
      StandardHead P.E f v ((data P.E f v s contact).base + (j : ℤ) * P.E.scale.restartLength))
    (j : ℕ) (F : Fields) {next : ℤ → Prop} {kind : Kind}
    (hStop : Stops P.E f F ((data P.E f v s contact).base + (j : ℤ) * P.E.scale.restartLength)
      G e₀ next (some q) kind b)
    (hKind : kind = .absorb ∨ kind = .nextSender)
    (hd : d ≤ P.E.searches.d) (hSmall : ShortPeriod d v)
    (hNone : P.deepSlots f v s k = ∅)
    (hLeft : P.E.center s ≤ k) (hEarly : s+P.I ≤ k)
    (hSpan : (P.E.searches.d : ℤ)^2 ≤ s + N - k)
    (hSeed : k + (P.E.searches.d : ℤ)^2 ≤ (data P.E f v s contact).base + P.E.scale.restartLength) :
    let pivot := (data P.E f v s contact).base + ((j + 1 : ℕ) : ℤ)*P.E.scale.restartLength
    let cut := k + (j : ℤ)*P.E.scale.restartLength
    P.moveRecord m f v cut pivot = P.run.record f pivot := by
  let base := (data P.E f v s contact).base
  let pivot := base + ((j+1 : ℕ) : ℤ)*P.E.scale.restartLength
  let first := base + N
  have hLen : P.E.scale.restartLength = N := P.length
  obtain ⟨_,hPure,hGrid⟩ := DeepDisagreementTrace.overrun_grid (A := P.E) P.geometry.bounds S P.long
    hG hStart hq hStd F hStop hKind
  dsimp only at hPure hGrid ⊢
  have hAt (i : ℕ) (hi : i ≤ j) :
      boundaryAt P.E f s (i+1) = first + (i : ℤ)*N ∧ P.run.Reach f (first + (i : ℤ)*N) := by
    have he := hGrid (i+1) (by omega) (by omega)
    rw [hLen] at he
    have ht : base + ((i+1 : ℕ) : ℤ)*N = first + (i : ℤ)*N := by
      dsimp only [first]; push_cast; ring
    rwa [show (data P.E f v s contact).base = base from rfl, ht] at he
  have hFirst : P.run.next f s = first := by
    have he := (hAt 0 (Nat.zero_le _)).1
    change (P.E.evaluate f s).ending = first
    simpa only [boundaryAt_succ,boundaryAt_zero,Nat.cast_zero,zero_mul,add_zero,Nat.zero_add] using he
  have hPivot : pivot = first + (j : ℤ)*N := by dsimp only [pivot,first]; rw [hLen]; push_cast; ring
  have hStage : P.E.center s ≤ first := by
    have hh := sq_nonneg (P.E.searches.d:ℤ)
    change k + _ ≤ base + P.E.scale.restartLength at hSeed
    change _ ≤ base + N
    omega
  have hFirstNone : P.run.record f first = none := by
    have hjN : 0 ≤ (j : ℤ)*N := by positivity
    have hSeedAt : k + (P.E.searches.d : ℤ)^2 ≤ first := by unfold first base; rwa [hLen] at hSeed
    rw [← hFirst]
    exact P.record_empty_of_no_deepSlot hStart hd (P.E.seed_spec.mp S.seed).1 hEarly hSpan
      (fun z hz hz' => hPure z (hLeft.trans hz) (by change z < pivot; rw [hPivot]; omega)) hNone
  have hNext (i : ℕ) (hi : i < j) : let t := first + (i : ℤ)*N; P.run.next f t = t+N := by
    dsimp only
    have hx := (hAt (i+1) (by omega)).1
    rw [boundaryAt_succ, (hAt i hi.le).1] at hx
    change P.run.next f (first + (i : ℤ)*N) = first + ((i+1 : ℕ) : ℤ)*N at hx
    rw [hx]
    push_cast
    ring
  have hAll (i : ℕ) (hi : i < j) : Record.allPure d N f (first + (i : ℤ)*N) = true := by
    obtain ⟨p,hp,hpd,hPer⟩ := hSmall
    have hL : 0 ≤ (i : ℤ)*N := by positivity
    have hR := mul_le_mul_of_nonneg_right (show (i : ℤ)+1 ≤ j by omega) (show (0 : ℤ) ≤ N by positivity)
    rw [add_mul,one_mul] at hR
    exact decide_eq_true ⟨v,p,hp,hpd,hPer,fun z hz hz' =>
      hPure z (by omega) (by change z < pivot; rw [hPivot]; omega)⟩
  have hBoundary : P.run.record f pivot = none := by
    rw [hPivot]
    exact P.record_none_over_pure j hFirstNone (fun i hi => (hAt i hi).2) hNext hAll
  exact P.moveRecord_at_grid_noSlot m hMem hNone hBoundary

theorem empty_record_of_short_absorb (H : P.SmallWindows) {t : ℤ}
    (ht : P.run.Reach f t) (hShort : ShortAbsorb P.E f t) :
    P.run.record f (P.run.next f t) = none := by
  have hEmpty : Record.feasible f P.layout t 1 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hBridge,hGood,_⟩ := P.small_step H (P.S.mem i) (P.feasible_suffix hi)
    rcases hShort with hEx | ⟨_,hBad⟩
    · exact Bool.false_ne_true (hBridge.1.symm.trans hEx.1)
    · exact hGood hBad
  rw [P.run.record_step f ht]
  exact Record.join_empty P.T f P.layout hEmpty _

theorem empty_record_of_seed_disagreement (H : P.SmallWindows) {t q : ℤ}
    (ht : P.run.Reach f t) (hSeed : P.E.seed f (P.E.center t) = some v)
    (hq : MarkerSearch.FirstAfter {z | f z ≠ v z} (P.E.center t) q)
    (hEnd : q < P.run.next f t)
    (hEarly : ∀ i : Slot M g K r, t + P.layout.position i ≤ P.E.center t) :
    P.run.record f (P.run.next f t) = none := by
  have hC := P.E.seed_spec.mp hSeed
  have hLen : (P.E.searches.d : ℤ)^2 ≤ q - P.E.center t := by
    have hSq := P.E.searches.seed_square
    by_contra! h
    exact hq.1 (hC.2 q hq.2.1 (by omega))
  have hn := P.no_bridge_of_long_disagreement H.small hC.1 hEarly hq.1 hEnd hLen
    (agrees_before_first hq)
  have hEmpty : Record.feasible f P.layout t 1 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hn (P.small_step H (P.S.mem i) (P.feasible_suffix hi)).1
  rw [P.run.record_step f ht]
  exact Record.join_empty P.T f P.layout hEmpty _

theorem record_out_of_absorb (H : P.SmallWindows) {q t cut : ℤ}
    (m : Message M X g K r h) (ht : P.run.Reach f t)
    (hb : b = P.run.next f t) (hq : q < b)
    (hEvidence : ShortAbsorb P.E f t ∨
      P.E.seed f (P.E.center t) = some v ∧ MarkerSearch.FirstAfter {z | f z ≠ v z} (P.E.center t) q)
    (hEarly : ∀ i : Slot M g K r, t + P.layout.position i ≤ P.E.center t) :
    P.recordOut m f v cut b .absorb = P.run.record f b := by
  rw [recordOut, ite_eq_right (by decide : Kind.absorb ≠ Kind.nextSender), hb]
  rcases hEvidence with hShort | ⟨hs,hFirst⟩
  · exact (P.empty_record_of_short_absorb H ht hShort).symm
  · exact (P.empty_record_of_seed_disagreement H ht hs hFirst (hb ▸ hq) hEarly).symm


/-- A receiver that consumes the disagreement clears its outgoing record.
The last episode either has the continuing seed and the disagreement in
its interior, or satisfies the short-absorption condition. -/
theorem record_out_consumed {q cut available : ℤ}
    (H : P.SmallWindows)
    {offset I : ℤ} {Δ : Set ℤ} {legal : (ℤ → α) → ℤ → Prop} {contact : Option ℤ} {middle : Bool}
    (S : Sender P.E f v legal Δ I s offset contact middle)
    (m : Message M X g K r h)
    {G : ℤ} (hG : 0 ≤ G) (hGmax : G ≤ P.E.scale.restartLength) (hOffset : 0 ≤ offset)
    (hStart : P.run.Reach f s) (hq : MarkerSearch.FirstAfter {z | f z ≠ v z} (P.E.center s) q)
    (hCenter : P.E.center s - s ≤ G)
    (hStd : ∀ j : ℕ, 0 < j →
      (data P.E f v s contact).base + (j : ℤ) * P.E.scale.restartLength + G ≤ q →
      StandardHead P.E f v ((data P.E f v s contact).base + (j : ℤ) * P.E.scale.restartLength))
    (F : Fields) (hMid : F.middle = middle)
    (hShift : F.row ≠ .marked → F.normalizedShift = (data P.E f v s contact).base - P.E.normalize v s)
    (hShiftBound : F.normalizedShift ≤ P.E.scale.width)
    (hMarked : F.row = .marked → P.E.normalize v s - 4*P.E.scale.width ≤ (data P.E f v s contact).base)
    (j : ℕ) (hRoom : (data P.E f v s contact).base + (j : ℤ) * P.E.scale.restartLength + offset + G ≤ q)
    {next : ℤ → Prop} {kind : Kind}
    (hStop : Stops P.E f F ((data P.E f v s contact).base + (j : ℤ)*P.E.scale.restartLength)
      G available next (some q) kind b)
    (hKind : kind ≠ .nextSender)
    (hEarly : ∀ t (i : Slot M g K r), t + P.layout.position i ≤ P.E.center t) :
    P.recordOut m f v cut b kind = P.run.record f b := by
  let base := (data P.E f v s contact).base
  let t := base + (j : ℤ)*P.E.scale.restartLength
  let pivot := t + P.E.scale.restartLength
  let bounds : P.E.Bounds := P.geometry.bounds
  have hLong : 11*P.E.scale.width < P.E.scale.restartLength := P.long
  have hπ := bounds.width_pos P.E
  have hPos : 0 < P.E.scale.restartLength := by omega
  have hToy : t + offset + G ≤ q := hRoom
  have hqB : q < b := by
    cases hStop with
    | tail hR _ =>
      unfold tailEnd
      split <;> omega
    | middle _ _ _ hB => exact DeepBounds.unmarked_endpoint_after bounds hB
    | absorb _ _ hi _ _ => exact hi
    | nextSender => exact (hKind rfl).elim
  rw [recordOut, ite_eq_right hKind]
  have hMove (u : ℤ) (hsu : s ≤ u) (hu : u + G ≤ q) :
      MarkerSearch.FirstAfter {z | f z ≠ v z} (P.E.center u) q := by
    have hc : P.E.center s ≤ P.E.center u := by unfold Parameters.center; omega
    have hd : P.E.center u ≤ q := by unfold Parameters.center at *; omega
    exact ⟨hq.1,hd,fun x hx hx' => hq.2.2 x hx (hc.trans hx')⟩
  have htSup : ∀ n : ℕ, 0 < n → s ≤ base + (n : ℤ)*P.E.scale.restartLength := by
    intro n hn
    have hb := (sender_base_range bounds S).1
    have hN : P.E.scale.restartLength ≤ (n : ℤ)*P.E.scale.restartLength := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ n by omega) hPos.le
    change s - 5*P.E.scale.width ≤ base at hb
    omega
  by_cases hFirst : kind = .tail ∨ kind = .middle
  · have hEnd := DeepDisagreementTrace.endpoint_of_first_rule bounds S hLong hOffset hq
      hCenter hStd F hMid hShift hShiftBound hMarked j hRoom hStop hFirst
    by_cases hj : j=0
    · have he : (P.E.evaluate f s).ending = b := by simpa only [ite_eq_left hj] using hEnd
      change P.run.next f s = b at he
      rw [← he]
      exact (P.empty_record_of_seed_disagreement H hStart S.seed hq (he.symm ▸ hqB) (hEarly s)).symm
    · have hj' := Nat.pos_of_ne_zero hj
      have hT : P.run.Reach f t :=
        DeepPhysical.reaches_grid_before_mismatch bounds S hLong hGmax hStart hq hStd j hj' (by omega)
      have hS := hStd j hj' (by change t+G≤q; omega)
      have he : (P.E.evaluate f t).ending = b := by simpa only [ite_eq_right hj] using hEnd
      change P.run.next f t = b at he
      rw [← he]
      exact (P.empty_record_of_seed_disagreement H hT hS.seed
        (hMove t (htSup j hj') (by omega)) (he.symm ▸ hqB) (hEarly t)).symm
  · change Stops P.E f F t G available next (some q) kind b at hStop
    cases hStop with
    | tail => simp at hFirst
    | middle => simp at hFirst
    | nextSender => exact (hKind rfl).elim
    | absorb lo _ _ _ hShort =>
      have hPivot : pivot = base + ((j+1 : ℕ) : ℤ)*P.E.scale.restartLength := by
        dsimp only [pivot,t]; push_cast; ring
      have hBefore : pivot ≤ q := by dsimp only [pivot]; omega
      have hB : P.run.Reach f pivot := by
        rw [hPivot]
        exact DeepPhysical.reaches_grid_before_mismatch bounds S hLong hGmax hStart hq hStd _
          (Nat.succ_pos _) (hPivot ▸ hBefore)
      change none = P.run.record f (P.run.next f pivot)
      by_cases hh : q - pivot ≤ G
      · exact (P.empty_record_of_short_absorb H hB (hShort hh)).symm
      · have hS : StandardHead P.E f v pivot := by
          rw [hPivot]
          exact hStd (j+1) (Nat.succ_pos _) (by rw [← hPivot]; omega)
        have h0 : s ≤ pivot := hPivot ▸ htSup (j+1) (Nat.succ_pos _)
        exact (P.empty_record_of_seed_disagreement H hB hS.seed
          (hMove pivot h0 (by omega)) hqB (hEarly pivot)).symm

end StarHeight.EarlyPlan.Program
