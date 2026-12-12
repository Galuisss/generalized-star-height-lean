module

public import StarHeight.EpisodeOuterFull
public import StarHeight.EpisodeOuterWord

@[expose] public section

namespace StarHeight
namespace EpisodeOuter

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers RightRegular
open StreamShift (shift)
open scoped Classical Computability

variable {α M W : Type*} [Monoid M] [Fintype M] [AddCommGroup W] [MetricSpace W]
  [Nonempty α] {g B : ℕ} [NeZero g]

/-- The geometric schedules and phase data used by the outer tests. -/
structure Sources.WordSetup (S : Sources α g B) (T : FreeMonoid α →* M)
    (E : EpisodeTerminal.Parameters α W) (C : ClockTests (Tag M g B) W) (ρ : ℝ) where
  bounds : E.Bounds
  modulus_pos : 0 < B
  width_div_modulus : E.searches.B ∣ (B : ℤ)
  same_lag : S.lag = E.lag
  restart_large : 30*E.scale.width ≤ E.scale.restartLength
  head : ℕ
  head_pos : 0 < head
  head_bound : (head : ℤ) ≤ E.scale.restartLength-11*E.scale.width
  terminal_window : E.Visible 0 0 head
  terminal_stop : E.scale.width+E.scale.stop ≤ head
  head_local : ∀ f f', AgreesOn f f' 0 head → (E.headFault f 0 ↔ E.headFault f' 0)
  contact_local : ∀ f f', AgreesOn f f' 0 head → E.contactBase f 0 = E.contactBase f' 0
  normalization_mod : ∀ v s, E.scale.modulus ∣ E.normalize v s-s
  normalization_translate : ∀ v s a, E.normalize (shift v a) (s+a) = E.normalize v s+a
  adjustment_translate : ∀ v v' a, E.adjustment (shift v a) (shift v' a) = E.adjustment v v'
  early_nonneg : 0 ≤ S.earlyEnd
  patch_min : Fintype.card M*E.searches.d ≤ E.adjustLength
  patch_end : S.earlyEnd+E.adjustLength ≤ 19*E.scale.width
  all_windows : S.FullWindows E 0 (E.scale.restartLength-11*E.scale.width)
  order : S.AnchorOrder 0 (19*E.scale.width)
  cut_range : ∀ role idx a, a ∈ S.offsets role idx →
    0 < S.lag+a ∧ S.earlyEnd ≤ S.lag+a ∧ S.lag+a ≤ 19*E.scale.width
  offsets_mod : ∀ role idx a, a ∈ S.offsets role idx → (B : ℤ) ∣ a
  offsets_span : ∀ a ∈ (S.plan T E).allOffsets, ∀ a' ∈ (S.plan T E).allOffsets, |a-a'| ≤ E.span
  seed_overlap : (E.searches.d : ℤ)^2+E.span ≤ E.searches.K
  right_slope : 0 ≤ S.references.rightSlope
  same_markers : ∀ f, S.references.rightSource.rule.markers f = S.extra.rule.markers f
  extra_inside : ∀ u : Fin B,
    S.references.rightSource.center-S.references.rightWidth ≤ S.extra.center+S.extra.left u.val ∧
    S.extra.center+S.extra.right u.val ≤ S.references.rightSource.center+S.references.rightWidth
  outgoing : ∀ role idx a, a ∈ S.offsets role idx → S.SendWindows E 0 (S.lag+a) role idx
  incoming : ∀ role idx k b, E.scale.restartLength-30*E.scale.width ≤ b-k →
    S.ReceiveWindows E k (b-tailWidth E) b role idx
  local_fault : ∀ f t, E.localFault f t ↔
    EpisodeLocal.Fault (S.references.references f) (fun j => (S.ordinary j).window f) (S.extra.window f) B t
  right_span : ∀ role idx a a', role ≠ .extra → a ∈ S.offsets role idx → a' ∈ S.offsets role idx →
    |a-a'| ≤ S.references.rightSpan
  ordinary_span : ∀ j i idx a a', a ∈ S.offsets (.main j) idx → a' ∈ S.offsets (.main j) idx →
    |a-a'| ≤ (S.ordinary i).span
  extra_span : ∀ j idx a a', a ∈ S.offsets (.main j) idx → a' ∈ S.offsets (.main j) idx →
    |a-a'| ≤ S.extra.span
  clock_ball : ∀ z ∉ E.badClock, ∀ tag, ∃ c, ∀ x, dist x c < ρ →
    x ∈ C.send tag ∧ z-x ∈ C.receive tag
  main_net : ∀ j idx z, ∃ a ∈ S.offsets (.main j) idx, dist (E.clock a) z < ρ
  left_family : ∀ f d, 19*E.scale.width ≤ d →
    (S.references.references f).left S.lag = none →
    ∀ idx, Nonempty ((S.plan T E).PeriodicFamily T E.clock ρ f 0 d .left idx)
  extra_family : ∀ f d idx, 19*E.scale.width ≤ d → (S.plan T E).index f 0 = idx.val →
    (S.references.references f).left S.lag ≠ none →
    ¬ EpisodeLocal.Fault (S.references.references f) (fun j => (S.ordinary j).window f) (S.extra.window f) B S.lag →
    outerSearch (S.extra.window f) S.lag idx.val = none →
    Nonempty ((S.plan T E).PeriodicFamily T E.clock ρ f 0 d .extra idx)
  ordinary_family : ∀ f d j idx, 19*E.scale.width ≤ d → (S.plan T E).index f 0 = idx.val →
    (S.references.references f).select B S.lag ≠ none →
    ¬ EpisodeLocal.Fault (S.references.references f) (fun j => (S.ordinary j).window f) (S.extra.window f) B S.lag →
    outerSearch ((S.ordinary j).window f) S.lag idx.val = none →
    Nonempty ((S.plan T E).PeriodicFamily T E.clock ρ f 0 d (.ordinary j) idx)
  nonempty_slot : ∃ role idx, (S.offsets role idx).Nonempty

namespace Sources.WordSetup

variable {S : Sources α g B} {T : FreeMonoid α →* M} {E : EpisodeTerminal.Parameters α W}
  {C : ClockTests (Tag M g B) W} {ρ : ℝ} (G : S.WordSetup T E C ρ)

noncomputable def code : EpisodeDecision α :=
  E.episodeDecision G.bounds G.head G.head_pos G.head_bound

omit [NeZero g] in
theorem actual {w : List α} (hw : w ∈ G.code.episodes) {f : ℤ → α} (hf : Realizes w 0 f) :
    (E.evaluate f 0).ending = w.length ∧ (E.evaluate f 0).regular = G.code.kind (w.take G.code.head) :=
  E.episodeDecision_actual G.bounds G.head G.head_pos G.head_bound G.terminal_window G.terminal_stop
    G.head_local G.contact_local hw hf

omit [NeZero g] in
theorem length_lower {w : List α} (hw : w ∈ G.code.episodes) :
    E.scale.restartLength-11*E.scale.width ≤ w.length := by
  have hf := EpisodeTerminal.Parameters.streamOf_realizes w
  have h := E.length_bounds G.bounds (EpisodeTerminal.Parameters.streamOf w) 0
  rw [(G.actual hw hf).1, sub_zero] at h
  exact h.1

omit [NeZero g] in
theorem before_tail {w : List α} (hw : w ∈ G.code.episodes) :
    19*E.scale.width ≤ (w.length:ℤ)-tailWidth E := by
  have h := G.length_lower hw
  unfold tailWidth
  omega

omit [Nonempty α] [NeZero g] in
include G in
theorem window_stop {f : ℤ → α} {k b Q : ℤ} (h : (S.plan T E).receiverGuard E f k b Q) :
    E.scale.restartLength-30*E.scale.width ≤ b-k := by
  obtain ⟨role,idx,a,ha⟩ := G.nonempty_slot
  let s := (S.plan T E).hypothesis k a
  have hRead := h a (Finset.mem_biUnion.mpr ⟨(role,idx),Finset.mem_univ _,ha⟩)
  have hb : (E.evaluate f s).ending = b := by
    change E.regularRead f s = some (Q,b) at hRead
    rw [E.regularRead_evaluate] at hRead
    cases hp : (E.evaluate f s).regular
    · simp [hp] at hRead
    · have hh : (E.evaluate f s).anchor = Q ∧ (E.evaluate f s).ending = b := by simpa [hp] using hRead
      exact hh.2
  have hlo := (E.length_bounds G.bounds f s).1
  have hcut := (G.cut_range role idx a ha).2.2
  have hs : s = k-S.lag-a := rfl
  rw [hb,hs] at hlo
  omega


set_option maxHeartbeats 2200000 in
/-- Install the outer word tests from their physical window schedule. -/
noncomputable def wordReads (β : (Fin g → Entry M) → V M)
    (hβ : ∀ d x, ∃ i : Fin g, ∀ m,
      action M (actualProduct (Function.update d i m)) x + β (Function.update d i m) =
        action M (actualProduct d) x + β d) :
    WordReads (S.plan T E) T E C β where
  code := G.code
  actual w hw f hf := G.actual hw hf
  exceptional_agrees w hw f f' hf hf' := by
    have hL : G.head ≤ w.length := hw.1
    have hAg : AgreesOn f f' 0 G.head := by
      intro x hx hx'
      exact (hf.agrees hf' List.prefix_rfl) x hx (by
        rw [zero_add]
        exact hx'.trans_le (by exact_mod_cast hL))
    have hhead := G.head_local f f' hAg
    have hh := E.evaluate_congr G.bounds G.terminal_window (by simpa only [zero_add] using G.terminal_stop)
      hAg hhead (G.contact_local f f' hAg)
    unfold EpisodeTerminal.Parameters.exceptional
    dsimp only
    rw [hh,hhead]
  anchor w hw f f' hf hf' := by
    have hL : G.head ≤ w.length := hw.1.1
    have hB : (G.head : ℤ) ≤ w.length := by exact_mod_cast hL
    have hVis : E.Visible 0 0 w.length :=
      ⟨CanonicalEpisodes.Parameters.Visible.mono E.searches G.terminal_window.search le_rfl hB,
        G.terminal_window.aux_left,G.terminal_window.aux_right.trans hB,G.terminal_window.end_right.trans hB⟩
    have hAg := hf.agrees hf' List.prefix_rfl
    have hRead := E.regularRead_congr G.bounds hVis (by simpa only [zero_add] using hAg)
    have hTrue := (G.actual hw.1 hf).2.trans hw.2
    have hTrue' := (G.actual hw.1 hf').2.trans hw.2
    rw [E.regularRead_evaluate, E.regularRead_evaluate] at hRead
    simp only [hTrue,hTrue',ite_true,Option.some.injEq,Prod.mk.injEq] at hRead
    exact hRead.1
  geometry w hw := by
    have h := G.before_tail hw.1
    have hp := G.patch_end
    have hTail := G.restart_large
    refine ⟨G.early_nonneg,?_ ,?_⟩
    · change S.earlyEnd ≤ _
      omega
    · unfold tailWidth
      omega
  cutRange w hw r u a ha := by
    have h := G.before_tail hw.1
    obtain ⟨_,h1,h2⟩ := G.cut_range r u a ha
    change S.earlyEnd ≤ 0+S.lag+a ∧ 0+S.lag+a ≤ _
    constructor <;> omega
  offsets_mod := G.offsets_mod
  patch w hw f _ := by
    apply S.patch T E G.bounds f 0 _ G.patch_min
    have h := G.before_tail hw.1
    have hp := G.patch_end
    omega
  order w hw f _ a ha := by
    have h := G.before_tail hw.1
    apply S.anchors_order T E G.modulus_pos _ a ha
    exact ⟨G.order.first,fun u => (G.order.last u).trans h,G.order.between⟩
  reads w hw f f' hf hf' := by
    have h := hf.agrees hf' List.prefix_rfl
    have hl := G.length_lower hw.1
    let l := E.scale.restartLength-11*E.scale.width
    have hAg : AgreesOn f f' 0 l := by
      intro x h0 h1
      exact h x h0 (by rw [zero_add]; exact h1.trans_le hl)
    exact S.full_reads T E G.modulus_pos G.all_windows hAg
  extra_absent f u hn := S.extra_empty T E (by exact_mod_cast G.modulus_pos) G.right_slope
    G.same_markers G.extra_inside f (0+S.lag) u hn
  send_local w f f' hf hf' x tag h := by
    obtain ⟨a,ha,hk⟩ := h.1
    have hV : S.SendWindows E 0 w.length tag.role tag.index := by
      have he : (w.length : ℤ) = S.lag+a := by simpa only [Plan.referenceOrigin,Sources.plan,
        Plan.withPredictions,Sources.raw,zero_add] using hk
      rw [he]
      exact G.outgoing tag.role tag.index a ha
    exact S.send_congr T E C β hV (by simpa only [zero_add] using hf.agrees hf' List.prefix_rfl) h
  receive_local w f f' k k' hf hf' y tag Q h := by
    let t := k'-k
    have hr : Realizes w k' (shift f t) := by
      have h := StreamShift.realizes hf t
      have ht : k+t=k' := by dsimp [t]; ring
      rwa [ht] at h
    have hShift := S.receive_translate T E C (by exact_mod_cast G.modulus_pos) G.right_slope
      G.normalization_translate G.adjustment_translate h t
    have hk : k+t=k' := by dsimp [t]; ring
    have hb : k+(w.length:ℤ)+t=k'+w.length := by omega
    have hd : k+(w.length:ℤ)-tailWidth E+t=k'+w.length-tailWidth E := by omega
    rw [hk,hb,hd] at hShift
    have hlo := G.window_stop h.1
    have hV := G.incoming tag.role tag.index k' (k'+w.length) (by omega)
    exact ⟨Q+t,S.receive_congr T E C G.bounds hV (hr.agrees hf' List.prefix_rfl) hShift⟩
  cover w hw hExc x := by
    let A := S.plan T E
    let f := EpisodeTerminal.Parameters.streamOf w
    let b : ℤ := w.length
    let d := b-tailWidth E
    let Q := (E.evaluate f 0).anchor
    have hf := EpisodeTerminal.Parameters.streamOf_realizes w
    obtain ⟨hEnd,hK⟩ := G.actual hw.1 hf
    have hreg : (E.evaluate f 0).regular = true := hK.trans hw.2
    have hRead : E.regularRead f 0 = some (Q,b) := by
      rw [E.regularRead_evaluate,hEnd,hreg]
      rfl
    have hhead : ¬ E.headFault f 0 := fun h => hExc ⟨hreg,Or.inl h⟩
    have hend : ¬ (E.evaluate f 0).endFault := fun h => hExc ⟨hreg,Or.inr (Or.inr h)⟩
    have hBad : E.clock (Q-A.referenceOrigin 0) ∉ E.badClock := by
      intro hh
      apply hExc
      refine ⟨hreg,Or.inr (Or.inl ?_)⟩
      simpa only [Plan.referenceOrigin,A,Sources.plan,Plan.withPredictions,Sources.raw,G.same_lag] using hh
    have hPhys : ¬ EpisodeLocal.Fault (S.references.references f) (fun j => (S.ordinary j).window f)
        (S.extra.window f) B S.lag := by
      intro hh
      apply hhead
      right
      left
      have hl : E.localFault f S.lag := (G.local_fault f S.lag).mpr hh
      simpa only [G.same_lag,zero_add] using hl
    have horigin : A.referenceOrigin 0 = S.lag := zero_add _
    have hLoc : ¬ EpisodeLocal.Fault (A.references f) (A.ordinary f) (A.extra f) B (A.referenceOrigin 0) := by
      rw [horigin]
      exact hPhys
    have hd := G.before_tail hw.1
    have hFit (a : ℤ) (ha : a ∈ A.allOffsets) : 0 < A.referenceOrigin 0+a ∧ A.referenceOrigin 0+a ≤ b := by
      obtain ⟨⟨r,u⟩,_,ha'⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨h0,_,h1⟩ := G.cut_range r u a ha'
      have ht := G.restart_large
      unfold tailWidth at hd
      change 0 < 0+S.lag+a ∧ 0+S.lag+a ≤ b
      change 19*E.scale.width ≤ b-(E.scale.restartLength-30*E.scale.width) at hd
      constructor <;> omega
    have hModE (a : ℤ) (ha : a ∈ A.allOffsets) : E.searches.B ∣ a := by
      obtain ⟨⟨r,u⟩,_,ha'⟩ := Finset.mem_biUnion.mp ha
      exact G.width_div_modulus.trans (G.offsets_mod r u a ha')
    have hGuard (a : ℤ) (ha : a ∈ A.allOffsets) : A.receiverGuard E f (A.referenceOrigin 0+a) b Q := by
      obtain ⟨⟨r,u⟩,_,ha'⟩ := Finset.mem_biUnion.mp ha
      exact A.guard_at_cut E G.bounds ha' hModE G.offsets_span G.seed_overlap G.normalization_mod hhead hend hRead
    obtain ⟨k,y,tag,hk,hkb,hS,hR⟩ := A.cover_stream T E C β hβ (d := d) G.modulus_pos hLoc
      G.offsets_mod G.right_span G.ordinary_span G.extra_span hFit hGuard (G.clock_ball _ hBad) G.main_net
      (fun hn => G.left_family f d hd (horigin ▸ hn))
      (fun idx hi hRef hn => G.extra_family f d idx hd hi (horigin ▸ hRef) hPhys (horigin ▸ hn))
      (fun j idx hi hRef hn => G.ordinary_family f d j idx hd hi (horigin ▸ hRef) hPhys (horigin ▸ hn))
      (fun idx => by
        rw [horigin]
        exact S.extra_empty T E (by exact_mod_cast G.modulus_pos) G.right_slope
          G.same_markers G.extra_inside f S.lag idx) x
    exact ⟨k,Q,y,tag,tag,hk,hkb,hS,hR⟩

end Sources.WordSetup
end EpisodeOuter
end StarHeight
