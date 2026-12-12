module

public import StarHeight.ProgramEarly
public import StarHeight.DeepPure

/-! A small periodic suffix rules out every receiver at the displaced
head. This forces a linear restart and prevents an early receive from
leaving a nonempty record. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program
open OAI.GeneralizedStarHeight LocalMarkers WordIntervals
open EpisodeTuple EpisodeTerminal EpisodeTerminal.Parameters EarlyState EarlyEnds
open DeepTracking DeepStop DeepCross DeepPure
open scoped Classical

variable {α W M : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N : ℕ}
  (P : Program α W M g K r d N) {f v : ℤ → α} {s p t e : ℤ}

structure SmallWindows : Prop where
  small : d ≤ P.E.searches.d
  span : 0 ≤ P.E.span
  visible : ∀ s p, p ∈ P.S.positions → ∀ t, |t-s| ≤ P.S.H →
    ∀ a, |a| ≤ P.E.span → P.E.searches.Visible (s+p) (s+N) (P.E.center t+a)
  local_clear : ∀ s p, p ∈ P.S.positions → ∀ t, |t-s| ≤ P.S.H →
    ∀ f v, ShortPeriod d v → AgreesOn f v (s+p) (s+N) → ¬P.E.localFault f (t+P.E.lag)
  normal : ∀ v, ShortPeriod d v → ∀ s, P.E.normalize v s = s

theorem small_data (H : P.SmallWindows) (hp : p ∈ P.S.positions) (ht : |t-s| ≤ P.S.H)
    (hv : ShortPeriod d v) (ha : AgreesOn f v (s+p) (s+N)) :
    ¬ P.E.headFault f t ∧ P.E.η f t = none ∧ P.E.ζ f t = none ∧
    P.E.seed f (P.E.center t) = some v ∧
    AgreesOn f v (P.E.center t) (t+P.E.scale.stop) := by
  have hv' : ShortPeriod P.E.searches.d v := by
    obtain ⟨l,hl,hld,h⟩ := hv
    exact ⟨l,hl,hld.trans_le H.small,h⟩
  have hh := H.visible _ _ hp _ ht
  have hc := hh 0 (by simpa using H.span)
  rw [add_zero] at hc
  have hB : P.E.Bounds := P.geometry.bounds
  have hN : P.E.scale.restartLength = N := P.length
  have hπ := hB.width_pos
  have hr : P.S.H + P.E.normalizationBound ≤ P.E.scale.width := P.geometry.near
  have hu := hB.bound_nonneg
  have := abs_le.mp ht
  have hd := physical_terminal_returns (A := P.E) hv' hc ha
  refine ⟨pure_head_no_fault hv' H.span hh ha (H.local_clear _ _ hp _ ht f v hv ha),
    hd.1,hd.2,P.E.seed_spec.mpr ⟨hv',fun i hi hi' =>
      ha i (hc.2.2.1.trans hi) (hi'.trans_le hc.2.2.2)⟩,?_⟩
  intro i hi hi'
  unfold EpisodeEndpoint.Scale.stop at hi'
  exact ha i (hc.2.2.1.trans hi) (by omega)

theorem small_ineligible (H : P.SmallWindows) (hp : p ∈ P.S.positions)
    (ht : |t-s| ≤ P.S.H) (h : SmallPeriodic d f (s+p) (s+N)) :
    ¬ P.S.eligible P.A f t := by
  obtain ⟨v,l,hl,hld,hper,ha⟩ := h
  have hv : ShortPeriod d v := ⟨l,hl,hld,hper⟩
  obtain ⟨hh,hη,_,hseed,hagree⟩ := P.small_data H hp ht hv ha
  rintro (h|h)
  · exact hh h
  have hs : Secondary P.E f t := h.1
  obtain ⟨v',q,b,_,hv',hq,_,_,_⟩ := secondary_anchor (A := P.E) P.geometry.sweep hs
  obtain rfl := Option.some.inj (hseed.symm.trans hv')
  rw [H.normal _ hv] at hq
  have hm := mismatch_found hq
  exact hm.1.1 (hagree _ hm.1.2.1 hm.2)

theorem small_head (H : P.SmallWindows) (hp : p ∈ P.S.positions)
    (hv : ShortPeriod d v) (ha : AgreesOn f v (s+p) (s+N)) :
    StandardHead P.E f v s ∧ P.S.contact P.A f s = none := by
  obtain ⟨hh,hη,hζ,hseed,_⟩ := P.small_data H hp (t := s) (by simpa using P.S.nonneg) hv ha
  have hnone : P.S.contact P.A f s = none := by
    cases hc : P.S.contact P.A f s with
    | none => rfl
    | some q =>
      obtain ⟨hk,hs⟩ := selectedContact_some hc
      have hd := P.S.diameter _ hk _ hs.passes.offset
      rw [show q.1-s-(q.1-q.2)=q.2-s by ring] at hd
      obtain ⟨l,hl,hld,hper⟩ := hv
      exact (P.small_ineligible H hp hd ⟨v,l,hl,hld,hper,ha⟩ (.inl hs.passes.eligible)).elim
  refine ⟨⟨hη,hζ,hseed,H.normal _ hv s,hh,?_⟩,hnone⟩
  rw [E,P.S.contact_value,hnone]
  rfl

theorem small_step (H : P.SmallWindows) (hp : p ∈ P.S.positions)
    (h : SmallPeriodic d f (s+p) (s+N)) :
    P.bridge f s ∧ ¬P.E.headFault f s ∧ P.S.contact P.A f s = none ∧
    ∀ r₀, P.localTerm f s r₀ = 0 := by
  have hd : |s-s| ≤ P.S.H := by simpa using P.S.nonneg
  have h₀ := P.small_ineligible H hp hd h
  have hh := h
  obtain ⟨v,l,hl,hld,hper,ha⟩ := hh
  have hv : ShortPeriod d v := ⟨l,hl,hld,hper⟩
  have ⟨hs,hc⟩ := P.small_head H hp hv ha
  have ⟨_,_,_,_,hagree⟩ := P.small_data H hp hd hv ha
  have ⟨hr,_,he⟩ := hs.full_restart hagree
  rw [show P.E.scale.restartLength = N from P.length] at he
  refine ⟨⟨hr,he,p,hp,h⟩,hs.good,hc,fun r₀ =>
    P.S.zero_correction P.A f (P.middle f) (P.F f) P.β h₀ hc ?_ _⟩
  intro k t ht
  exact P.small_ineligible H hp (P.near ht) h (P.S.accepts_eligible P.A f ht.2.1)

theorem feasible_suffix {i : Slot M g K r} (hi : i ∈ Record.feasible f P.layout s 1) :
    SmallPeriodic d f (s+P.S.position i) (s+N) := by
  have ht := hi 0
  simp only [Fin.val_zero,Nat.cast_zero,zero_mul,add_zero,zero_add,Nat.cast_one,one_mul,
    P.placed] at ht
  obtain ⟨v,l,hl,hld,hper,ha⟩ := ht
  have hpos : 0 ≤ P.S.position i := by
    rw [← P.placed]
    have hl := P.layout.sorted (Fin.zero_le (P.layout.index i).castSucc)
    rw [P.layout.start] at hl
    exact (add_nonneg hl (by positivity)).trans (P.layout.interior i).1
  exact ⟨v,l,hl,hld,hper,fun x hx hx' => ha x hx (by omega)⟩

theorem record_reset (H : P.SmallWindows) (hs : P.run.Reach f s)
    {k : ℤ} (hp : P.pair f s k t) : P.run.record f (P.run.next f s) = none := by
  have hnone : Record.feasible f P.layout s 1 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact P.small_ineligible H (P.S.mem i) (P.near hp) (P.feasible_suffix hi)
      (P.S.accepts_eligible P.A f hp.2.1)
  rw [P.run.record_step f hs]
  exact Record.join_empty _ _ _ hnone _

end StarHeight.EarlyPlan.Program
