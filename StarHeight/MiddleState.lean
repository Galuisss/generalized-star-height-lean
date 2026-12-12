module

public import StarHeight.InitialTail

/-! A nonempty middle continuation is decoded on the standard phase.
The receiver applies its shear at the translated common point. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program
open OAI.GeneralizedStarHeight LocalMarkers WordIntervals
open EarlyState EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint
open DeepStop DeepHead DeepCross DeepTracking
open scoped Classical

variable {α W M X : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N h : ℕ}
  (P : Program α W M g K r d N) (B : Mail α W M X g K r d N h P)
  {m : Message M X g K r h} {f v : ℤ → α} {s a e t q k b : ℤ} {x : Space M}

structure Completion : Prop where
  regular : ∀ f v s q, P.FrameLaw f s → P.middle f s → ¬P.E.headFault f s →
    P.S.contact P.A f s = none → P.E.seed f (P.E.center s) = some v →
    (P.E.evaluate f s).disagreement = some q → ∀ x,
    let u := P.E.normalize v s + 40*P.E.scale.width
    P.act (piece f s (P.run.next f s)) x =
      L (product P.T f u (P.run.next f s)) (shear (B.completed f v (P.E.normalize v s) q)
        (L (product P.T f s u) x))
  zero : ∀ f v s q, StandardHead P.E f v s → AgreesOn f v s q →
    MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q →
    65*P.E.scale.restartLength ≤ 100*(q-s) → (P.E.evaluate f s).regular = false →
    B.completed f v s q = 0

theorem middle_of_threshold {s q : ℤ}
    (hskip : SkippedAt P.E f s) (hη : P.E.η f s = none)
    (hseed : P.E.seed f (P.E.center s) = some v) (hnear : Near P.E v P.Δ s)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q)
    (hlo : 65*P.E.scale.restartLength ≤ 100*(q-P.E.normalize v s))
    (hhi : q-P.E.normalize v s < P.E.scale.upper ((q-P.E.normalize v s)%P.E.scale.modulus))
    (ha : AgreesOn f v (s+P.I) q) :
    P.middle f s ∧ (P.E.evaluate f s).disagreement = some q := by
  have hB : P.E.Bounds := P.geometry.bounds
  have hπ := hB.width_pos
  have hu := upper_lt hB (q-P.E.normalize v s)
  have hstop : q < P.E.normalize v s+P.E.scale.stop := by unfold Scale.stop;omega
  have hn : P.E.nextMismatch f v (P.E.center s) (P.E.normalize v s) = some q := by
    rw [nextMismatch,first_mismatch_from_disagreement hq,ite_eq_left hstop]
  have hr : (P.E.evaluate f s).regular = true ∧ (P.E.evaluate f s).disagreement = some q := by
    simp only [evaluate,hη,hseed,unmarked,hn,Scale.unmarkedEnd,ite_eq_left hhi]
    split_ifs <;> simp
  have hex : P.E.exceptional f s :=
    hskip.resolve_left (fun he => Bool.false_ne_true (he.symm.trans hr.1))
  exact ⟨⟨hex,hη,v,q,hseed,hr.2,hlo,hnear,ha⟩,hr.2⟩

theorem shift_middle {s : ℤ} (hmid : P.middle f s) (hh : ¬ P.E.headFault f s)
    (hc : P.S.contact P.A f s = none) (mem : Memory M g K r) :
    P.localTerm f s mem = 0 := by
  have h : P.S.eligible P.A f s := .inr ⟨⟨hmid.1,hh⟩,by
    rintro ⟨_,_,_,_,he,_⟩
    rw [hc] at he
    contradiction⟩
  rw [localTerm,Scheme.correction,ite_eq_left h,ite_eq_left hmid]

namespace Path
variable {P B} (R : P.Path B m f v s a e x)
include R

theorem initial_middle (C : P.Completion B) (hmid : m.middle = true)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q)
    (hK : MarkerSearch.FirstAfter {i | f i ≠ v i} k q)
    (hk : k = P.pivot f v s+a) (hqb : q < b) (he : P.run.next f s = b)
    (hlo : 65*P.E.scale.restartLength ≤ 100*(q-P.pivot f v s))
    (hhi : q-P.pivot f v s < P.E.scale.upper ((q-P.pivot f v s)%P.E.scale.modulus))
    (ha : AgreesOn f v (P.point f v s) k) :
    P.run.state f e x b = P.deliver B m f v k (P.pivot f v s) b .middle := by
  obtain ⟨hct,hnear,hpure⟩ := R.sender.middle_tests hmid
  have hc : P.S.contact P.A f s = none := by simpa [contactOrigin] using hct
  have hnorm := (P.plain_pivot R.sender hc).1
  have hh := R.sender.good_head
  have hv := R.sender.seed
  have hs : SkippedAt P.E f s := Boundaries.next_skipped P.geometry.bounds P.long
    R.actual.parsed R.start R.before
  have hpure' : AgreesOn f v (s+P.I) q := by
    intro i hi hi'
    rcases lt_or_ge i k with h|h
    · exact hpure i hi (by rwa [hk] at h)
    exact agrees_before_first hK i h hi'
  obtain ⟨hM,hd⟩ := P.middle_of_threshold hs R.sender.no_marker hv hnear hq
    (by rwa [←hnorm]) (by rwa [←hnorm]) hpure'
  have hstate := P.update R.start R.clear x
  have hsent : m.state = L (product P.T f s (P.point f v s)) (P.run.state f e x s) := by
    simpa only [sendState,hc] using R.dispatch.1
  rw [P.shift_middle hM hh hc,add_zero,C.regular _ _ _ _ (R.actual.frame _ R.start R.before)
    hM hh hc hv hd,←hnorm,he] at hstate
  have hqm : mismatch f v k b = some q := MarkerSearch.search_some.mpr ⟨hK,by omega⟩
  have hz := P.off_band B (t := P.pivot f v s) hK (fun h => not_le.mpr hhi h.1) b m
  rw [deliver,hz,add_zero,hsent,P.tailProduct_eq ha (R.point_le_end he)]
  have hh' : P.endShear B m f v k (P.pivot f v s) b .middle = B.completed f v (P.pivot f v s) q := by
    simp [endShear,hqm]
  rw [hh']
  exact hstate

end Path
end StarHeight.EarlyPlan.Program
