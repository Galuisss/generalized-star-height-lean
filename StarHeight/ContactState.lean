module

public import StarHeight.Delivery

/-! At a contact the transmitting vector includes the entire correction
before the common final shear. No invertibility of the action is needed. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program
open OAI.GeneralizedStarHeight WordIntervals LocalMarkers RightRegular
open EarlyState EpisodeTerminal EpisodeTerminal.Parameters DeepHead DeepStop
open scoped Classical

variable {α W M X : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N h : ℕ}
  (P : Program α W M g K r d N)
  (B : Mail α W M X g K r d N h P)
  {f v : ℤ → α} {s k t b e q a : ℤ} {legal Δ mid}
  {m : Message M X g K r h} {x : Space M}

theorem restart_ineligible (hr : (P.E.evaluate f s).regular = false)
    (hh : ¬P.E.headFault f s) : ¬ P.S.eligible P.A f s := by
  rintro (h|h)
  · exact hh h
  exact Bool.false_ne_true (hr.symm.trans h.1.1.1)

theorem marked_ineligible (hc : P.S.contact P.A f s = some (k,t))
    (hm : MarkedException P.E f s t) : ¬ P.S.eligible P.A f s := by
  obtain ⟨_,hh,_,hne,q,hq,hgate⟩ := hm
  rintro (h|h)
  · exact hh h
  obtain ⟨m,he⟩ := Option.ne_none_iff_exists'.mp hne
  exact h.2 ⟨k,t,m,q,hc,he,hq,hgate⟩

theorem contact_base (S : Sender P.E f v legal Δ P.I s a (P.contactOrigin f s) mid)
    (hc : P.S.contact P.A f s = some (k,t)) :
    P.pivot f v s = (P.E.evaluate f t).base := by
  have hc' : P.contactOrigin f s = some t := by rw [contactOrigin,hc];rfl
  obtain ⟨hh,_,he⟩ := P.contactOrigin_spec hc'
  rw [S.contact_base,DeepHead.contactBase,hc',Option.map_some,P.headBase_at_fault hh] at he
  rw [pivot,hc']
  exact Option.some.inj he

theorem contact_state (hd : P.dispatch B m f v s k
      (P.run.state f e x s,P.run.record f s))
    (hb : P.run.Reach f s) (hclear : P.clear f e s) (hlaw : P.FrameLaw f s)
    {l : ℤ} (hc : P.S.contact P.A f s = some (l,t))
    (hi : ¬P.S.eligible P.A f s)
    (hf : (P.F f s).psi = B.front f s t)
    (ht : (P.F f s).tail = (P.F f t).tail) :
    P.run.state f e x (P.run.next f s) = (P.F f t).tail m.state := by
  have hd' := hd.1
  simp only [sendState,hc] at hd'
  rw [P.update hb hclear,localTerm,P.S.contact_correction _ _ _ _ _ hi hc ht,hd',map_add]
  congr 1
  · have hh := hlaw 1 (P.run.state f e x s)
    simp only [one_mul,Frame.apply,ht,hf] at hh
    have hid (z : Space M) : L 1 z = z := by simp
    rw [hid] at hh
    exact hh.symm
  · rw [hf]

theorem plain_state (hd : P.dispatch B m f v s k
      (P.run.state f e x s,P.run.record f s))
    (hb : P.run.Reach f s) (hclear : P.clear f e s) (hlaw : P.PlainLaw f s)
    (hr : (P.E.evaluate f s).regular = false) (hh : ¬P.E.headFault f s)
    (hc : P.S.contact P.A f s = none) (hl : s ≤ P.point f v s)
    (hu : P.point f v s ≤ P.run.next f s) :
    P.run.state f e x (P.run.next f s) =
      L (product P.T f (P.point f v s) (P.run.next f s)) m.state +
        P.localTerm f s (P.run.record f s) := by
  have hd' := hd.1
  simp only [sendState,hc] at hd'
  rw [P.update hb hclear,P.act_linear (hlaw hr hh hc),hd',L_append,← product_append P.T f hl hu]

theorem initial_no_pair (S : Sender P.E f v legal Δ P.I s a (P.contactOrigin f s) mid)
    (hc : P.S.contact P.A f s = none) (hr : (P.E.evaluate f s).regular = false)
    (ha : AgreesOn f v (P.E.center s) (P.E.normalize v s + P.E.scale.stop)) :
    ∀ k t, ¬P.pair f s k t := by
  intro k t hp
  have hs := P.restart_ineligible hr S.good_head
  have hsec : EarlyEnds.Secondary P.E f t :=
    (show P.S.candidate P.A f t from
      (P.S.no_contact_pair P.A f hp.2.1 hp.1 hs hc).selected.passes.eligible).1
  obtain ⟨v',q,u,_,hv',hq,hu,_,_⟩ := EarlyEnds.secondary_anchor (A := P.E) P.geometry.sweep hsec
  have hnear := P.near hp
  obtain rfl := P.E.overlap_seeds S.seed hv' (P.overlap hnear)
  have hB : P.E.Bounds := P.geometry.bounds
  have h₁ := DeepKeep.regular_distance_upper hB hu
  have h₂ := hB.normalization v s
  have h₃ := hB.normalization v t
  have hπ := hB.width_pos
  have h₄ : P.S.H + P.E.normalizationBound ≤ P.E.scale.width := P.geometry.near
  have := abs_le.mp hnear
  have h₅ : q < P.E.normalize v s + P.E.scale.stop := by unfold EpisodeEndpoint.Scale.stop;omega
  have hq' := (mismatch_found hq).1
  apply hq'.1
  rcases le_or_gt (P.E.center s) q with h|h
  · exact ha q h h₅
  · have h₆ := P.overlap hnear
    have h₇ := abs_le.mp (show |P.E.center s - P.E.center t| ≤ P.E.searches.K by
      have := sq_nonneg (P.E.searches.d:ℤ);omega)
    exact (P.E.seed_spec.mp hv').2 q hq'.2.1 (by omega)

theorem initial_linear (S : Sender P.E f v legal Δ P.I s a (P.contactOrigin f s) mid)
    (hd : P.dispatch B m f v s k (P.run.state f e x s,P.run.record f s))
    (hb : P.run.Reach f s) (hclear : P.clear f e s) (hlaw : P.PlainLaw f s)
    (hr : (P.E.evaluate f s).regular = false) (hc : P.S.contact P.A f s = none)
    (ha : AgreesOn f v (P.E.center s) (P.E.normalize v s + P.E.scale.stop))
    (hl : s ≤ P.point f v s) (hu : P.point f v s ≤ P.run.next f s) :
    P.run.state f e x (P.run.next f s) = L (product P.T f (P.point f v s) (P.run.next f s)) m.state := by
  rw [P.plain_state B hd hb hclear hlaw hr S.good_head hc hl hu,localTerm,
    P.S.zero_correction P.A f (P.middle f) (P.F f) P.β (P.restart_ineligible hr S.good_head)
      hc (P.initial_no_pair S hc hr ha),add_zero]

end StarHeight.EarlyPlan.Program
