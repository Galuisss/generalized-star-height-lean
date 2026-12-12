module

public import StarHeight.StandardDelivery

/-! Products in an episode with the first disagreement advanced by
whole turns. This calculation works without cancellation in the monoid. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program
open OAI.GeneralizedStarHeight LocalMarkers WordIntervals RightRegular
open EarlyState EpisodeTerminal EpisodeTerminal.Parameters DeepCross DeepHead DeepStop
open EpisodeEndpoint EarlyEnds
open scoped Classical

variable {α W M X : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N h : ℕ}
  (P : Program α W M g K r d N) (B : Mail α W M X g K r d N h P)
  {f v : ℤ → α} {s t e k b q a z u : ℤ}
  {m : Message M X g K r h}

omit [Fintype M] in
theorem advanced_product (T : FreeMonoid α →* M)
    (h₀ : 0 ≤ a) (hp : Function.Periodic v a) (ha : AgreesOn f v u q)
    (hl : u+a ≤ q) (hk : k ≤ q) (hb : q ≤ b) :
    product T (advanced f q a) u (b-a) = product T (complete f v k) (u+a) b := by
  have he := StreamShift.product T (advanced f q a) u (b-a) a
  rw [sub_add_cancel] at he
  rw [←he]
  apply product_congr T (by omega)
  intro i hi hi'
  change advanced f q a (i-a) = _
  rcases lt_or_ge i q with h|h
  · rw [advanced,ite_eq_left (by omega),ha _ (by omega) (by omega)]
    have hper : v (i-a) = v i := by simpa only [sub_add_cancel] using (hp (i-a)).symm
    rw [hper]
    rcases lt_or_ge i k with h'|h'
    · exact (complete_before f v h').symm
    rw [complete_after f v h',ha _ (by omega) h]
  rw [advanced,ite_eq_right (by omega),sub_add_cancel,complete_after f v (by omega)]

theorem effective_advanced (mem : Memory M g K r)
    (hm : m.effective = P.through f v s mem)
    (h₀ : 0 ≤ a) (hp : Function.Periodic v a)
    (ha : AgreesOn f v (P.point f v s) q)
    (hI : s+P.I ≤ P.point f v s) (hl : P.point f v s+a ≤ q)
    (hk : k ≤ q) (hb : q ≤ b) (ht : t=P.pivot f v s+a) :
    m.effective * P.tailProduct f v k t b =
      (List.ofFn (P.tuple f s mem)).prod * product P.T (advanced f q a) (s+P.I) (b-a) := by
  have he : product P.T (advanced f q a) (s+P.I) (P.point f v s) =
      product P.T f (s+P.I) (P.point f v s) :=
    product_congr _ hI (fun i _ hi => ite_eq_left (by omega))
  rw [hm,through,mul_assoc,product_append P.T (advanced f q a) hI (by omega),he,
    advanced_product P.T h₀ hp ha hl hk hb,tailProduct,ht,point,add_right_comm (P.pivot f v s) a]

theorem target_true {l : ℤ}
    (h : P.S.target P.A f (P.middle f) s = some (k,l)) (hc : P.S.contact P.A f s = none) :
    P.pair f s k l := by
  simp only [Scheme.target,hc] at h
  split at h
  · rename_i he
    have ht := he.choose_spec
    rw [Option.some.inj h] at ht
    exact ht
  contradiction

theorem target_secondary (C : P.Contacts B) (hh : ¬P.E.headFault f s)
    (hr : (P.E.evaluate f s).regular = false) (hc : P.S.contact P.A f s = none)
    (w : Fin g → M) :
    P.S.correction P.A f (P.middle f) (P.F f) P.β s w =
      P.subtractAt ((List.ofFn w).prod * product P.T f (s+P.I) (P.run.next f s))
        ((P.S.target P.A f (P.middle f) s).map (fun z => (z.1-s,z.1-z.2))) := by
  have hs := P.restart_ineligible hr hh
  apply P.subtract_eq hs (C.plain f s hc hh hr)
  intro l t ht
  have hp := P.target_true ht hc
  exact C.secondary f t (P.S.no_contact_pair P.A f hp.2.1 hp.1 hs hc).selected.passes.eligible

theorem on_band {f v : ℤ → α} {s q : ℤ} (hh : ¬P.E.headFault f s)
    (hη : P.E.η f s = none) (hv : P.E.seed f (P.E.center s) = some v)
    (hc : P.S.contact P.A f s = none)
    (hQ : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q)
    (hl : P.E.scale.upper ((q-P.E.normalize v s)%P.E.scale.modulus) ≤ q-P.E.normalize v s)
    (hu : q-P.E.normalize v s < P.E.scale.stop) :
    (P.E.evaluate f s).regular = false ∧ P.run.next f s = q+15*P.E.scale.width := by
  have hr := P.late_restart hη hv hQ hl
  have hct : P.E.contactBase f s = none := by rw [E,P.S.contact_value,hc];rfl
  refine ⟨hr,?_⟩
  change (P.E.evaluate f s).ending = _
  rw [DeepActual.evaluate_false_eq_restart hη hv hr]
  simp [restart,hh,hct,nextMismatch,first_mismatch_from_disagreement hQ,
    show q < P.E.normalize v s+P.E.scale.stop by omega,Scale.restartEnd,hu]

theorem late_without_contact {z : ℤ} (hm : m.row = .plain)
    (hQ : MarkerSearch.FirstAfter {i | f i ≠ v i} k q)
    (hz : q < b)
    (hl : P.E.scale.upper ((q-z)%P.E.scale.modulus) ≤ q-z)
    (hu : q-z < P.E.scale.stop) :
    P.lateTerm B m f v k z b = P.subtractAt (m.effective*P.tailProduct f v k z b)
      (B.decode m.head f v z q) := by
  have hq : mismatch f v k b = some q := MarkerSearch.search_some.mpr ⟨hQ,by omega⟩
  simp only [lateTerm,hm,hq,ite_true,ite_eq_left (And.intro hl hu)]

end StarHeight.EarlyPlan.Program
