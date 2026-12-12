module

public import StarHeight.LateTerm

/-! A bridge has no delayed term. The advanced receiver also computes
zero, because every surviving secondary candidate would be middle. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program
open OAI.GeneralizedStarHeight LocalMarkers WordIntervals
open EarlyState EpisodeTerminal EpisodeTerminal.Parameters DeepCross DeepHead DeepStop
open EpisodeEndpoint EarlyEnds
open scoped Classical

variable {α W M X : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N h : ℕ}
  (P : Program α W M g K r d N) (B : Mail α W M X g K r d N h P)
  {f v : ℤ → α} {s t e k b q a z u : ℤ}
  {m : Message M X g K r h} {legal Δ mid}

/-- Twice the early offset range precedes the end of the early interval. -/
def inset : Prop := ∀ p ∈ P.S.positions, ∀ δ ∈ P.Δ, p+δ ≤ P.I

theorem bridge_zero (G : P.GridWindows) (H : P.SmallWindows) (hI : P.inset)
    (hbr : P.bridge f s)
    (S : Sender P.E f v legal Δ P.I s a (P.contactOrigin f s) mid)
    (hc : P.S.contact P.A f s = none) (R : P.AdvancedAt B m f v s t q)
    (hl : P.E.scale.upper ((q-t)%P.E.scale.modulus) ≤ q-t)
    (hu : q-t < P.E.scale.stop) (w : Fin g → M) :
    let f' := advanced f q (t-P.E.headBase f s)
    P.S.correction P.A f' (P.middle f') (P.F f') P.β s w = 0 := by
  obtain ⟨_,_,p,hp,u,l,hl₀,hl₁,hper,ha⟩ := hbr
  have hv : ShortPeriod d u := ⟨l,hl₀,hl₁,hper⟩
  have hstd := (P.small_head H hp hv ha).1
  obtain rfl := Option.some.inj (S.seed.symm.trans hstd.seed)
  have hnorm := hstd.normalized
  have he := (P.plain_pivot S hc).2.trans hnorm
  let a' := t-P.E.headBase f s
  let f' := advanced f q a'
  have hrel : q-a'-P.E.normalize v s = q-t := by unfold a';omega
  have hr : (P.E.evaluate f' s).regular = false :=
    P.late_restart R.unmarked R.seed R.first (by rwa [hrel])
  have hs := P.restart_ineligible hr R.good
  refine P.S.zero_correction _ _ _ _ _ hs R.none ?_ _
  intro k u hp'
  have hsec : P.S.candidate P.A f' u :=
    (P.S.no_contact_pair P.A f' hp'.2.1 hp'.1 hs R.none).selected.passes.eligible
  have hgap := hI p hp (-(u-s)) (P.offset_range_of_pair hp').2
  have hN : P.E.scale.restartLength = N := P.length
  have hB : P.E.Bounds := P.geometry.bounds
  have hπ := hB.width_pos
  have hmin := (DeepActual.upper_ge_minimum hB _).trans hl
  unfold Scale.stop at hu
  refine P.neighbor_middle R.seed hnorm hp' hsec.1 R.first G.size (by omega) ?_
  intro i hi hi'
  change advanced f q a' i = v i
  change i < q-a' at hi'
  exact (ite_eq_left hi').trans (ha i (by omega) (by omega))

theorem not_delivered (S : Sender P.E f v legal Δ P.I s a (P.contactOrigin f s) mid)
    (hQ : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q)
    (hbad : ¬(P.E.scale.upper ((q-t)%P.E.scale.modulus) ≤ q-t ∧ q-t < P.E.scale.stop))
    (e : ℤ) : P.post f e (P.run.record f) s t = 0 := by
  have hn : ¬∃ q, P.targets f e s t q := by
    rintro ⟨q',_,v',hv',hq',_,hl,hu⟩
    obtain rfl := Option.some.inj (S.seed.symm.trans hv')
    obtain rfl := MarkerSearch.firstAfter_unique hQ (mismatch_found hq').1
    exact hbad ⟨hl,hu⟩
  rw [post,dite_eq_right hn]

theorem off_band (hQ : MarkerSearch.FirstAfter {i | f i ≠ v i} k q)
    (hbad : ¬(P.E.scale.upper ((q-t)%P.E.scale.modulus) ≤ q-t ∧ q-t < P.E.scale.stop))
    (b : ℤ) (m : Message M X g K r h) : P.lateTerm B m f v k t b = 0 := by
  simp only [lateTerm,first_mismatch_from_disagreement hQ]
  split_ifs <;> simp [hbad]

theorem send_post (C : P.Contacts B) (G : P.GridWindows) (H : P.SmallWindows)
    (hI : P.inset)
    (S : Sender P.E f v legal Δ P.I s a (P.contactOrigin f s) mid)
    (hr : (P.E.evaluate f s).regular = false)
    (hrow : m.row = .plain ↔ P.S.contact P.A f s = none)
    (hm : m.effective = P.through f v s (P.run.record f s))
    (ha : AgreesOn f v (P.point f v s) q) (hearly : s+P.I ≤ P.point f v s)
    (hQ : MarkerSearch.FirstAfter {i | f i ≠ v i} k q)
    (hQ' : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q)
    (hqe : q < e)
    (j : ℕ) (hj : 0 < j) (ht : t = P.pivot f v s + (j:ℤ)*N)
    (hR : P.S.contact P.A f s = none →
      (P.E.scale.upper ((q-t)%P.E.scale.modulus) ≤ q-t ∧ q-t < P.E.scale.stop) →
      P.AdvancedAt B m f v s t q ∧ b = q+15*P.E.scale.width) :
    P.lateTerm B m f v k t b = P.post f e (P.run.record f) s t := by
  by_cases hc : P.S.contact P.A f s = none
  · by_cases hb : P.E.scale.upper ((q-t)%P.E.scale.modulus) ≤ q-t ∧ q-t < P.E.scale.stop
    · obtain ⟨hcert,hend⟩ := hR hc hb
      by_cases hbr : P.bridge f s
      · rw [P.on_band_eq B C S hc (hrow.mpr hc) hcert _ hm ha hearly hQ hend G.size hb.1 hb.2,
          P.bridge_zero B G H hI hbr S hc hcert hb.1 hb.2,
          P.no_post (fun h => h.2.2.2 hbr)]
      apply P.deferred B C S hc (hrow.mpr hc) hcert hm ha hearly hQ hend G.size
      rw [(P.plain_pivot S hc).1] at ht
      exact ⟨⟨hr,S.good_head,hc,hbr⟩,v,S.seed,MarkerSearch.search_some.mpr ⟨hQ',by omega⟩,
        ⟨j,hj,ht⟩,hb⟩
    rw [P.off_band B hQ hb,P.not_delivered S hQ' hb]
  rw [lateTerm,ite_eq_right (mt hrow.mp hc),P.no_post (fun h => hc h.2.2.1)]

end StarHeight.EarlyPlan.Program
