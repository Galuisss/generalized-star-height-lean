module

public import StarHeight.CommitState
public import StarHeight.AdvancedMail

/-! Specialization of the state transport equations to the actual
outer correction and standard completion. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program
open OAI.GeneralizedStarHeight LocalMarkers WordIntervals RightRegular
open EpisodeTerminal EpisodeTerminal.Parameters EarlyState EpisodeOuter DeepStop
open Params
open scoped Classical

variable {α W M : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N h l Z : ℕ} [NeZero l]
  (P : Program α W M g K r d N) (Q : Normalization α P.E.searches.d)
  (S : Sources α l Z) (C : ClockTests (Tag M l Z) W) (β : (Fin l → Entry M) → V M)

local notation "A" => (S.plan P.T P.E)
local notation "B" => (P.advancedMail (h := h) Q S C β)

theorem actual_contacts
    (hF : P.F = frame A P.T P.E C β P.contactOrigin) (hI : P.I = S.earlyEnd) :
    P.Contacts B := by
  constructor
  · intro f s k t hc hh huse
    have hco : P.contactOrigin f s = some t := by rw [contactOrigin,hc];rfl
    have ht := (P.contactOrigin_spec hco).1
    rw [hF,frame_contact _ _ _ _ _ hh hco huse,frame_familyOne _ _ _ _ _ ht]
    exact ⟨rfl,rfl⟩
  · intro f t ht y
    rw [hF,frame_familyOne _ _ _ _ _ ht]
    rfl
  · intro f s hc hh hr m x
    have hco : P.contactOrigin f s = none := by rw [contactOrigin,hc];rfl
    rw [hF,frame_no_contact _ _ _ _ _ hh hco,hI]
    exact familyTwo_restart _ _ _ _ _ hr _ _
  · intro f t ht
    have hh : ¬P.E.headFault f t := ht.1.2
    have hr : (P.E.evaluate f t).regular = true := ht.1.1.1
    rw [hF,frame,ite_eq_right hh]
    cases hc : P.contactOrigin f t with
    | none => rfl
    | some u =>
      have hne : ¬MarkedException P.E f t u := by
        intro hm
        obtain ⟨⟨k,u'⟩,h,k'⟩ := Option.map_eq_some_iff.mp hc
        change u' = u at k'
        subst u'
        exact P.marked_ineligible h hm (.inr ht)
      simp only [hr,Bool.true_eq_false,or_false,hne,ite_false]
      rfl

theorem actual_completion
    (hF : P.F = frame A P.T P.E C β P.contactOrigin) (hI : P.I = S.earlyEnd)
    (hshort : P.I ≤ P.E.scale.width)
    (hlong : 100*P.E.scale.width ≤ P.E.scale.restartLength)
    (hmid : ∀ f v s q, P.middle f s → P.E.seed f (P.E.center s) = some v →
      (P.E.evaluate f s).disagreement = some q →
      sigma A P.T P.E C β f s (P.E.normalize v s+40*P.E.scale.width) =
        completedCorrection A P.T P.E C β f v (P.E.normalize v s) q)
    (hv : ∀ t, P.E.searches.Visible t (t+P.E.scale.restartLength-20*P.E.scale.width) (P.E.center t)) :
    P.Completion B := by
  have hB : P.E.Bounds := P.geometry.bounds
  have hπ := hB.width_pos
  constructor
  · intro f v s q hframe hm hh hc hseed hd x
    have hco : P.contactOrigin f s = none := by rw [contactOrigin,hc];rfl
    let u := P.E.normalize v s+40*P.E.scale.width
    let b := (P.E.evaluate f s).ending
    have hnorm := hB.normalization v s
    have hU := hB.bound_le_width
    have hlen := P.E.length_bounds hB f s
    change P.E.scale.restartLength-11*P.E.scale.width ≤ b-s ∧ b-s ≤
      P.E.scale.restartLength+4*P.E.scale.width at hlen
    have hu : u ≤ b := by unfold u;omega
    have hsu : s ≤ u := by unfold u;omega
    have hcut : b-tailWidth P.E ≤ u := by unfold tailWidth u;omega
    have hid (z : Space M) : L 1 z = z := by simp
    have hact := hframe 1 x
    rw [one_mul,hid,hF,frame_no_contact _ _ _ _ _ hh hco,familyTwo_apply,
      show (A).earlyEnd = P.I from hI.symm] at hact
    have h₀ : 0 ≤ P.I := by
      have h := P.layout.sorted (Fin.zero_le (Fin.last g))
      rwa [P.layout.start] at h
    have h₁ : s+P.I ≤ b := by omega
    change P.act (piece f s b) x = L (product P.T f u b) (shear
      (completedCorrection A P.T P.E C β f v (P.E.normalize v s) q) (L (product P.T f s u) x))
    rw [show P.run.next f s = b from rfl] at hact
    rw [←hact,←product_append P.T f (by omega : s ≤ s+P.I) h₁,
      sigma_transport A P.T P.E C β f s u (fun _ => hcut) hu,hmid f v s q hm hseed hd,
      L_transport,L_append,←product_append P.T f hsu hu]
  · intro f v s q hstd ha hq _ hr
    have h₀ := hv s
    have he : AgreesOn f (complete f v q) s (s+P.E.scale.restartLength-20*P.E.scale.width) :=
      complete_agrees ha
    have hη : P.E.η (complete f v q) s = none :=
      (P.E.searches.searches_congr h₀ he).1.symm.trans hstd.no_marker
    have hseed : P.E.seed (complete f v q) (P.E.center s) = some v :=
      (P.E.seed_congr (f := f) (f' := complete f v q)
        (fun i hi hi' => he _ (h₀.2.2.1.trans hi) (hi'.trans_le h₀.2.2.2))).symm.trans hstd.seed
    have hfirst : MarkerSearch.FirstAfter {i | complete f v q i ≠ v i} (P.E.center s) q :=
      ⟨by simpa using hq.1,hq.2.1,fun i hi _ => le_of_not_gt (fun h => hi (complete_before _ _ h))⟩
    have hup : P.E.scale.upper ((q-s)%P.E.scale.modulus) ≤ q-s := by
      by_contra! h
      have hstop : q < s+P.E.scale.stop := by
        have := DeepTracking.upper_lt hB (q-s)
        unfold EpisodeEndpoint.Scale.stop
        omega
      simp only [evaluate,hstd.no_marker,hstd.seed,unmarked,hstd.normalized,nextMismatch,
        DeepCross.first_mismatch_from_disagreement hq,ite_eq_left hstop,
        EpisodeEndpoint.Scale.unmarkedEnd,ite_eq_left h] at hr
      split_ifs at hr
    have hfalse := P.late_restart hη hseed hfirst (by rwa [hstd.normalized])
    change completedCorrection A P.T P.E C β f v s q = 0
    simp [completedCorrection,sigma,hfalse]

end StarHeight.EarlyPlan.Program
