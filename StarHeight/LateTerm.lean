module

public import StarHeight.AdvanceProduct

/-! Identification of a decoded late correction with the local term
on the advanced word. -/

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

structure AdvancedAt (m : Message M X g K r h) (f v : ℤ → α) (s t q : ℤ) : Prop where
  base : P.E.headBase f s = P.pivot f v s
  offset : 0 ≤ t-P.E.headBase f s
  periodic : Function.Periodic v (t-P.E.headBase f s)
  good : ¬ P.E.headFault (advanced f q (t-P.E.headBase f s)) s
  unmarked : P.E.η (advanced f q (t-P.E.headBase f s)) s = none
  seed : P.E.seed (advanced f q (t-P.E.headBase f s)) (P.E.center s) = some v
  none : P.S.contact P.A (advanced f q (t-P.E.headBase f s)) s = Option.none
  first : MarkerSearch.FirstAfter {i | advanced f q (t-P.E.headBase f s) i ≠ v i}
    (P.E.center s) (q-(t-P.E.headBase f s))
  decode : let f' := advanced f q (t-P.E.headBase f s)
           B.decode m.head f v t q =
             (P.S.target P.A f' (P.middle f') s).map (fun z => (z.1-s,z.1-z.2))

theorem plain_pivot (S : Sender P.E f v legal Δ P.I s a (P.contactOrigin f s) mid)
    (hc : P.S.contact P.A f s = none) :
    P.pivot f v s = P.E.normalize v s ∧ P.E.headBase f s = P.E.normalize v s := by
  simp [pivot,contactOrigin,hc,headBase,S.no_marker,S.seed]

theorem on_band_eq (C : P.Contacts B)
    (S : Sender P.E f v legal Δ P.I s a (P.contactOrigin f s) mid)
    (hc : P.S.contact P.A f s = none) (row : m.row = .plain)
    (R : P.AdvancedAt B m f v s t q)
    (mem : Memory M g K r) (hm : m.effective = P.through f v s mem)
    (ha : AgreesOn f v (P.point f v s) q)
    (hI : s+P.I ≤ P.point f v s)
    (hQ : MarkerSearch.FirstAfter {i | f i ≠ v i} k q)
    (he : b = q+15*P.E.scale.width) (hLong : 100*P.E.scale.width ≤ P.E.scale.restartLength)
    (hl : P.E.scale.upper ((q-t)%P.E.scale.modulus) ≤ q-t)
    (hu : q-t < P.E.scale.stop) :
    let f' := advanced f q (t-P.E.headBase f s)
    P.lateTerm B m f v k t b =
      P.S.correction P.A f' (P.middle f') (P.F f') P.β s (P.tuple f s mem) := by
  have hB : P.E.Bounds := P.geometry.bounds
  have hπ := hB.width_pos
  have hmin := (DeepActual.upper_ge_minimum hB _).trans hl
  have hbase := (P.plain_pivot S hc).2
  have hq : q-(t-P.E.headBase f s)-P.E.normalize v s = q-t := by omega
  have ⟨hr,hEnd⟩ := P.on_band R.good R.unmarked R.seed R.none R.first (by rwa [hq]) (by rwa [hq])
  rw [show q-(t-P.E.headBase f s)+15*P.E.scale.width=b-(t-P.E.headBase f s) by omega] at hEnd
  have hfit : P.point f v s + (t-P.E.headBase f s) ≤ q := by unfold point;rw [R.base];omega
  dsimp only
  rw [P.late_without_contact B row hQ (by omega) hl hu,P.target_secondary B C R.good hr R.none,hEnd]
  have hdec := R.decode
  dsimp only at hdec
  rw [hdec,P.effective_advanced mem hm R.offset R.periodic ha hI hfit hQ.2.1 (by omega)
    (show t = P.pivot f v s + (t-P.E.headBase f s) by rw [R.base];ring)]

theorem immediate (C : P.Contacts B)
    (S : Sender P.E f v legal Δ P.I s a (P.contactOrigin f s) mid)
    (hc : P.S.contact P.A f s = none) (row : m.row = .plain)
    (R : P.AdvancedAt B m f v s (P.pivot f v s) q)
    (mem : Memory M g K r) (hm : m.effective = P.through f v s mem)
    (ha : AgreesOn f v (P.point f v s) q) (hI : s+P.I ≤ P.point f v s)
    (hQ : MarkerSearch.FirstAfter {i | f i ≠ v i} k q)
    (he : b = q+15*P.E.scale.width) (hLong : 100*P.E.scale.width ≤ P.E.scale.restartLength)
    (hl : P.E.scale.upper ((q-P.pivot f v s)%P.E.scale.modulus) ≤ q-P.pivot f v s)
    (hu : q-P.pivot f v s < P.E.scale.stop) :
    P.lateTerm B m f v k (P.pivot f v s) b = P.localTerm f s mem := by
  have hh := P.on_band_eq B C S hc row R mem hm ha hI hQ he hLong hl hu
  have hid : advanced f q 0 = f := by funext i; simp [advanced]
  simpa only [R.base,sub_self,hid,localTerm] using hh

theorem deferred (C : P.Contacts B)
    (S : Sender P.E f v legal Δ P.I s a (P.contactOrigin f s) mid)
    (hc : P.S.contact P.A f s = none) (row : m.row = .plain)
    (R : P.AdvancedAt B m f v s t q)
    (hm : m.effective = P.through f v s (P.run.record f s))
    (ha : AgreesOn f v (P.point f v s) q) (hI : s+P.I ≤ P.point f v s)
    (hQ : MarkerSearch.FirstAfter {i | f i ≠ v i} k q)
    (he : b = q+15*P.E.scale.width) (hLong : 100*P.E.scale.width ≤ P.E.scale.restartLength)
    (ht : P.targets f e s t q) :
    P.lateTerm B m f v k t b = P.post f e (P.run.record f) s t := by
  rw [P.post_eq ht]
  obtain ⟨_,_,_,_,_,hl,hu⟩ := ht
  exact P.on_band_eq B C S hc row R _ hm ha hI hQ he hLong hl hu

end StarHeight.EarlyPlan.Program
