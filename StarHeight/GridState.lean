module

public import StarHeight.ContactSeed
public import StarHeight.EarlyLanguage
public import StarHeight.CarryProduct
public import StarHeight.DeepProgramClear

/-! Summing contributions along a whole stretch of matching restarts.
Any correction waiting for a later disagreement is still absent before
the final grid interval. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program
open OAI.GeneralizedStarHeight LocalMarkers WordIntervals RightRegular
open EpisodeTerminal EpisodeTerminal.Parameters DeepHead DeepStop DeepTracking
open DeepGridTrajectory EarlyState DeepCross
open scoped Classical

variable {α W M X : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N h : ℕ}
  (P : Program α W M g K r d N) (B : Mail α W M X g K r d N h P)
  {f v : ℤ → α} {s t e k b q a : ℤ} {legal Δ mid} {x : Space M}
  {m : Message M X g K r h}

structure Contacts : Prop where
  front : ∀ f s k t, P.S.contact P.A f s = some (k,t) → ¬ P.E.headFault f s →
    ((P.E.evaluate f s).regular = false ∨ MarkedException P.E f s t) →
    (P.F f s).psi = B.front f s t ∧ (P.F f s).tail = (P.F f t).tail
  tail : ∀ f t, P.E.headFault f t → ∀ y,
    let R := P.E.evaluate f t
    let δ := match R.seed,R.disagreement with
      | some v, some q =>
        if R.ending = q+15*P.E.scale.width ∧ P.E.scale.restartLength-22*P.E.scale.width ≤ q-R.base ∧
            q-R.base < P.E.scale.stop then B.completed f v R.base q else 0
      | _, _ => 0
    (P.F f t).tail y = L (product P.T f (R.base+40*P.E.scale.width) R.ending) (shear δ y)
  plain : ∀ f s, P.S.contact P.A f s = none → ¬ P.E.headFault f s →
    (P.E.evaluate f s).regular = false → ∀ m x, (P.F f s).apply m x =
      L (m*product P.T f (s+P.I) (P.run.next f s)) x
  secondary : ∀ f t, P.S.candidate P.A f t → (P.F f t).tail = LinearMap.id

theorem no_contact_at_standard (T : StandardHead P.E f v s) : P.S.contact P.A f s = none := by
  have h := T.no_contact
  change (P.S.terminal P.A).contactBase f s = none at h
  rw [P.S.contact_value] at h
  simpa using h

theorem standard_zero (T : StandardHead P.E f v s) (hcen : s ≤ P.E.center s)
    (hp : AgreesOn f v (P.E.center s) (s+P.E.scale.stop)) (r₀ : Memory M g K r) :
    P.localTerm f s r₀ = 0 := by
  have hB : P.E.Bounds := P.geometry.bounds
  have hn := P.no_contact_at_standard T
  have hs : FrontVeto.Start P.E f v s := ⟨T.no_marker,T.no_anchor,T.seed,T.good,T.no_contact⟩
  have hsend : Sender P.E f v (fun _ _ => True) ∅ P.I s 0 (P.contactOrigin f s) false := by
    rw [contactOrigin,hn]
    have h := hs.sender hB hcen
    exact ⟨h.no_marker,h.good_head,h.seed,h.contact_base,h.displacement,h.auxiliary_agrees,
      h.continuation,h.legal_cut,by simp⟩
  have hr := (T.full_restart hp).1
  have hnone := P.initial_no_pair hsend hn hr (by rwa [T.normalized])
  exact P.S.zero_correction _ _ _ _ _ (P.restart_ineligible hr T.good) hn hnone _

theorem full_first (C : P.Contacts B)
    (S : Sender P.E f v legal Δ P.I s a (P.contactOrigin f s) mid)
    (hd : P.dispatch B m f v s k (P.run.state f e x s,P.run.record f s))
    (hb : P.run.Reach f s) (hc : P.clear f e s) (hframe : P.FrameLaw f s)
    (hplain : P.PlainLaw f s)
    (hstart : s ≤ P.point f v s) (hfit : 40*P.E.scale.width ≤ P.E.scale.restartLength)
    (hpure : AgreesOn f v (P.E.center s) (P.pivot f v s+P.E.scale.restartLength)) :
    let b := P.pivot f v s+P.E.scale.restartLength
    P.run.Reach f b ∧ P.run.state f e x b = L (product P.T f (P.point f v s) b) m.state := by
  have hB : P.E.Bounds := P.geometry.bounds
  have hp := (sender_base_range hB S).1
  change s-5*P.E.scale.width ≤ P.pivot f v s at hp
  have := (hB.normalization v s).2
  have hπ := hB.width_pos
  have hstop : P.E.normalize v s + P.E.scale.stop ≤ P.pivot f v s+P.E.scale.restartLength := by
    unfold EpisodeEndpoint.Scale.stop
    omega
  have hstop' : P.pivot f v s+P.E.scale.stop ≤ P.pivot f v s+P.E.scale.restartLength := by
    unfold EpisodeEndpoint.Scale.stop
    omega
  have hnorm : AgreesOn f v (P.E.center s) (P.E.normalize v s + P.E.scale.stop) :=
    fun i hi hi' => hpure _ hi (hi'.trans_le hstop)
  obtain ⟨hr,he⟩ := first_full_restart S hpure hstop (by unfold EpisodeEndpoint.Scale.stop;omega)
  change P.run.next f s = P.pivot f v s + P.E.scale.restartLength at he
  dsimp only
  rw [←he]
  refine ⟨Boundaries.step hb (.inl hr) (P.run.positive f s),?_⟩
  cases hct : P.S.contact P.A f s with
  | none =>
    apply P.initial_linear B S hd hb hc hplain hr hct hnorm hstart
    rw [he,point]
    exact add_le_add_right hfit _
  | some pair =>
    obtain ⟨l,t⟩ := pair
    have hco : P.contactOrigin f s = some t := by rw [contactOrigin,hct];rfl
    have hh := (P.contactOrigin_spec hco).1
    have ht := P.contactOrigin_end S.good_head hco (.inl hr)
    have hne := P.contact_unbroken S hct (fun i hi hi' => hpure _ hi (hi'.trans_le hstop'))
    obtain ⟨hfront,htail⟩ := C.front _ _ _ _ hct S.good_head (.inl hr)
    rw [P.contact_state B hd hb hc hframe hct (P.restart_ineligible hr S.good_head) hfront htail,
      C.tail f t hh]
    have hbase := (P.contact_base S hct).symm
    cases (P.E.evaluate f t).seed <;> simp [hne,hbase,ht,point,Run.next,run]

theorem pure_no_post (hs : P.clear f e s) (hst : s ≤ t)
    (hpure : AgreesOn f v (P.E.center s) (t+P.E.scale.stop))
    (hseed : ∀ z, P.run.Reach f z → s ≤ z → z < t → P.E.seed f (P.E.center z) = some v) :
    Delayed.sum P.E f (P.post f e (P.run.record f)) t = 0 := by
  apply Finset.sum_eq_zero
  intro z hz
  obtain ⟨hz,hb⟩ := Finset.mem_filter.mp hz
  have hzt := (Finset.mem_Ico.mp hz).2
  rcases lt_or_ge z s with h|h
  · exact hs _ hb h _ hst
  have hn : ¬∃ q, P.targets f e z t q := by
    rintro ⟨q,_,u,hu,hq,_,_,hstop⟩
    obtain rfl := Option.some.inj (hu.symm.trans (hseed z hb h hzt))
    have hm := (mismatch_found hq).1
    have hc : P.E.center s ≤ P.E.center z := by unfold center;omega
    exact hm.1 (hpure q (hc.trans hm.2.1) (by omega))
  rw [post,dite_eq_right hn]

theorem full_grid (C : P.Contacts B)
    (S : Sender P.E f v legal Δ P.I s a (P.contactOrigin f s) mid)
    (hd : P.dispatch B m f v s k (P.run.state f e x s,P.run.record f s))
    (hb : P.run.Reach f s) (hc : P.clear f e s) (B₀ : P.RegularRun f e)
    (hfit : 40*P.E.scale.width ≤ P.E.scale.restartLength)
    (hcenter : ∀ t, t ≤ P.E.center t) (n : ℕ) (hn : 0 < n)
    (hpure : AgreesOn f v (P.E.center s) (P.pivot f v s+(n:ℤ)*P.E.scale.restartLength))
    (hEnd : P.pivot f v s+(n:ℤ)*P.E.scale.restartLength ≤ e)
    (hStd : ∀ j : ℕ, 0 < j → j < n →
      StandardHead P.E f v (P.pivot f v s+(j:ℤ)*P.E.scale.restartLength)) :
    let b := P.pivot f v s+(n:ℤ)*P.E.scale.restartLength
    P.run.Reach f b ∧ P.run.state f e x b = L (product P.T f (P.point f v s) b) m.state := by
  have hB : P.E.Bounds := P.geometry.bounds
  have hπ := hB.width_pos
  have hstart : s ≤ P.point f v s := by
    have hh : s - 5*P.E.scale.width ≤ P.pivot f v s := (sender_base_range hB S).1
    unfold point
    omega
  have hpos : 0 < P.E.scale.restartLength := by omega
  induction n with
  | zero => omega
  | succ j ih =>
    by_cases hj : j = 0
    · subst j
      simp only [Nat.zero_add,Nat.cast_one,one_mul] at hpure hEnd ⊢
      have hg : s - 5*P.E.scale.width ≤ P.pivot f v s := (sender_base_range hB S).1
      have hse : s < e := by omega
      exact P.full_first B C S hd hb hc (B₀.frame s hb hse) (B₀.plain s hb hse) hstart hfit hpure
    have hj' : 0 < j := Nat.pos_of_ne_zero hj
    let t := P.pivot f v s+(j:ℤ)*P.E.scale.restartLength
    have he : P.pivot f v s+(j.succ:ℤ)*P.E.scale.restartLength =
        t+P.E.scale.restartLength := by unfold t;push_cast;ring
    rw [he] at hpure hEnd
    have hSmall := fun i hi hi' => hStd i hi (Nat.lt_succ_of_lt hi')
    have hp : AgreesOn f v (P.E.center s) t := fun i hi hi' => hpure i hi (by omega)
    obtain ⟨ht,hx⟩ := ih hj' hp (by change t ≤ e;omega) hSmall
    have hge : P.point f v s ≤ t := by
      have hh := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ (j:ℤ) by omega) hpos.le
      rw [one_mul] at hh
      unfold point
      exact add_le_add_right (hfit.trans hh) _
    have hst := hstart.trans hge
    have hstd := hStd _ hj' (Nat.lt_succ_self j)
    have hp' : AgreesOn f v (P.E.center s) (t+P.E.scale.stop) :=
      fun i hi hi' => hpure _ hi (by unfold EpisodeEndpoint.Scale.stop at hi';omega)
    have h₀ : P.E.center s ≤ P.E.center t := by unfold center;omega
    have hstd' : StandardHead P.E f v t := hstd
    have hag : AgreesOn f v (P.E.center t) (t+P.E.scale.stop) :=
      fun i hi hi' => hp' _ (h₀.trans hi) hi'
    obtain ⟨hr,_,hend⟩ := hstd'.full_restart hag
    change P.run.next f t = t+P.E.scale.restartLength at hend
    have hclear := P.pure_no_post hc hst hp'
      (consumed_before_grid hB S P.long j hj' hp hSmall hb)
    have hstep := P.run.state_step f e x ht
    change P.run.state f e x (P.run.next f t) =
      P.act (piece f t (P.run.next f t)) (P.run.state f e x t) +
      (P.localTerm f t (P.run.record f t) +
        Delayed.sum P.E f (P.post f e (P.run.record f)) t) at hstep
    have ha := B₀.plain t ht (by omega) hr hstd'.good (P.no_contact_at_standard hstd')
    change P.run.state f e x t = _ at hx
    rw [P.standard_zero hstd' (hcenter t) hag,hclear,zero_add,add_zero,P.act_linear ha,
      hx,L_append,←product_append P.T f hge (P.run.positive f t).le] at hstep
    dsimp only
    rw [he,←hend]
    exact ⟨Boundaries.step ht (.inl hr) (P.run.positive f _),hstep⟩

end StarHeight.EarlyPlan.Program
