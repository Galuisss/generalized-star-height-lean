module

public import StarHeight.EpisodeOuterCoverage
public import StarHeight.EpisodeOuterPeriodic

@[expose] public section

namespace StarHeight
namespace EpisodeOuter

open OAI.GeneralizedStarHeight WordIntervals RightRegular EpisodeLocal
open scoped Classical

variable {α M W : Type*} [Monoid M] [Fintype M] [AddCommGroup W] [MetricSpace W]
  {g B : ℕ} [NeZero g]

/-- A periodic progression lies in one role and keeps its prefix product fixed. -/
structure Plan.PeriodicFamily (A : Plan α M g B) (T : FreeMonoid α →* M)
    (φ : ℤ →+ W) (ρ : ℝ) (f : ℤ → α) (s d : ℤ) (role : Role g) (idx : Fin B) where
  points : Finset ℤ
  subset : points ⊆ A.offsets role idx
  net : ∀ z, ∃ a ∈ points, dist (φ a) z < ρ
  product : M
  constant : ∀ a ∈ points, A.backward f s *
    WordIntervals.product T f (s+A.earlyEnd) (A.referenceOrigin s+a) = product
  range : ∀ a ∈ points, s+A.earlyEnd ≤ A.referenceOrigin s+a ∧ A.referenceOrigin s+a ≤ d

omit [NeZero g] in
theorem Plan.periodic_family_fields (A : Plan α M g B) (T : FreeMonoid α →* M)
    (φ : ℤ →+ W) (ρ : ℝ) {f : ℤ → α} {s d : ℤ} {role : Role g} {idx : Fin B}
    (S : A.PeriodicFamily T φ ρ f s d role idx) (flag : Bool) (x : V M) :
    ∃ tag : Tag M g B, tag.role = role ∧ tag.index = idx ∧ tag.referenceLeft = flag ∧
      tag.input = action M (product T f s (s+A.earlyEnd) * A.forward f s) x ∧
      ∀ a ∈ S.points, A.PeriodicInput T f s (A.referenceOrigin s+a) tag ∧
        Plan.PeriodicOutput T f (A.referenceOrigin s+a) d tag := by
  let X := action M (product T f s (s+A.earlyEnd) * A.forward f s) x
  let Y := action M (A.backward f s * product T f (s+A.earlyEnd) d) X
  let tag : Tag M g B := ⟨role,flag,idx,X,Y,0,S.product,1,fun _ => (1,1,1,1)⟩
  refine ⟨tag,rfl,rfl,rfl,rfl,?_⟩
  intro a ha
  refine ⟨(S.constant a ha).symm,?_⟩
  let k := A.referenceOrigin s+a
  obtain ⟨hL,hR⟩ := S.range a ha
  have hProd := S.constant a ha
  change _ * product T f (s+A.earlyEnd) k = _ at hProd
  change Y = action M (product T f k d) (action M S.product X)
  rw [← hProd, ← LinearMap.comp_apply, ← action_mul, mul_assoc, ← product_append T f hL hR]

omit [Monoid M] [Fintype M] [AddCommGroup W] [MetricSpace W] [NeZero g] in
theorem right_reference_stable (R : References) {B t v : ℤ}
    (h : ¬ R.Unstable B t) (hmod : B ∣ v) (hv : |v| ≤ R.rightSpan) :
    R.right B (t+v) = R.right B t := by
  by_contra hn
  apply h
  refine ⟨v,hmod,hv,?_⟩
  intro he
  have hh : R.right B t = R.right B (t+v) := by
    simpa only [References.right,add_right_comm t v R.rightCenter] using he
  exact hn hh.symm

omit [MetricSpace W] [AddCommGroup W] [NeZero g] in
/-- The stable right reference supplies the receiver's residue when the left
reference was absent. -/
theorem Plan.periodic_right_ref (A : Plan α M g B) {f : ℤ → α} {s a : ℤ} {tag : Tag M g B}
    (ha : a ∈ A.offsets tag.role tag.index)
    (hRef : ¬ (A.references f).Unstable B (A.referenceOrigin s))
    (hMod : ∀ a ∈ A.offsets tag.role tag.index, (B : ℤ) ∣ a)
    (hspan : ∀ a' ∈ A.offsets tag.role tag.index, |a-a'| ≤ (A.references f).rightSpan)
    (hRight : tag.referenceLeft = false → ∃ m,
      (A.references f).right B (A.referenceOrigin s) = some m ∧
      (m-A.referenceOrigin s)%B = tag.index.val) :
    A.rightReferenceOK f (A.referenceOrigin s+a) tag := by
  unfold Plan.rightReferenceOK
  cases hflag : tag.referenceLeft
  · obtain ⟨m,hm,hidx⟩ := hRight hflag
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨m,?_ ,?_⟩
    · rw [← hidx]
      apply Int.modEq_iff_dvd.mpr
      have h : m-A.referenceOrigin s-(m-(A.referenceOrigin s+a))=a := by ring
      rw [h]
      exact hMod a ha
    · intro a' ha'
      rw [add_sub_assoc,right_reference_stable _ hRef (dvd_sub (hMod a ha) (hMod a' ha')) (hspan a' ha'),hm]
  · simp

set_option maxHeartbeats 1200000 in
/-- This theorem uses the main-role nets for the active coordinate and the
already prepared periodic families for the available empty searches. -/
theorem Plan.cover_stream (A : Plan α M g B) (T : FreeMonoid α →* M)
    (E : EpisodeTerminal.Parameters α W) (C : ClockTests (Tag M g B) W)
    (β : (Fin g → Entry M) → V M) (hβ : ∀ d x, ∃ i : Fin g, ∀ m,
      action M (actualProduct (Function.update d i m)) x + β (Function.update d i m) =
        action M (actualProduct d) x + β d)
    {f : ℤ → α} {s d b Q : ℤ} {ρ : ℝ} (hB : 0 < B)
    (hFault : ¬ EpisodeLocal.Fault (A.references f) (A.ordinary f) (A.extra f) B (A.referenceOrigin s))
    (hMod : ∀ r idx a, a ∈ A.offsets r idx → (B : ℤ) ∣ a)
    (hRightSpan : ∀ r idx a a', r ≠ .extra → a ∈ A.offsets r idx → a' ∈ A.offsets r idx →
      |a-a'| ≤ (A.references f).rightSpan)
    (hOrdSpan : ∀ j i idx a a', a ∈ A.offsets (.main j) idx → a' ∈ A.offsets (.main j) idx →
      |a-a'| ≤ (A.ordinary f i).span)
    (hExtraSpan : ∀ j idx a a', a ∈ A.offsets (.main j) idx → a' ∈ A.offsets (.main j) idx →
      |a-a'| ≤ (A.extra f).span)
    (hFit : ∀ a ∈ A.allOffsets, s < A.referenceOrigin s+a ∧ A.referenceOrigin s+a ≤ b)
    (hGuard : ∀ a ∈ A.allOffsets, A.receiverGuard E f (A.referenceOrigin s+a) b Q)
    (hBall : ∀ tag, ∃ c, ∀ z, dist z c < ρ →
      z ∈ C.send tag ∧ E.clock (Q - A.referenceOrigin s)-z ∈ C.receive tag)
    (hMain : ∀ j idx z, ∃ a ∈ A.offsets (.main j) idx, dist (E.clock a) z < ρ)
    (hLeft : (A.references f).left (A.referenceOrigin s) = none →
      ∀ idx, Nonempty (A.PeriodicFamily T E.clock ρ f s d .left idx))
    (hExtra : ∀ idx, A.index f s = idx.val →
      (A.references f).left (A.referenceOrigin s) ≠ none →
      outerSearch (A.extra f) (A.referenceOrigin s) idx.val = none →
        Nonempty (A.PeriodicFamily T E.clock ρ f s d .extra idx))
    (hOrd : ∀ i idx, A.index f s = idx.val →
      (A.references f).select B (A.referenceOrigin s) ≠ none →
      outerSearch (A.ordinary f i) (A.referenceOrigin s) idx.val = none →
        Nonempty (A.PeriodicFamily T E.clock ρ f s d (.ordinary i) idx))
    (hEmpty : ∀ u : Fin B, (A.references f).right B (A.referenceOrigin s) = none →
      outerSearch (A.extra f) (A.referenceOrigin s) u.val = none)
    (x : V M) :
    ∃ k y tag, s < k ∧ k ≤ b ∧ A.Send T C E.clock β f s k x tag ∧
      A.Receive T E C f k d b Q y tag := by
  let t := A.referenceOrigin s
  let R := A.references f
  have hUnst : ¬ R.Unstable B t := fun h => hFault (Or.inl h)
  have all_of_slot (r : Role g) (idx : Fin B) {a : ℤ} (ha : a ∈ A.offsets r idx) :
      a ∈ A.allOffsets := Finset.mem_biUnion.mpr ⟨(r,idx),Finset.mem_univ _,ha⟩
  have complete (tag : Tag M g B) (P : Finset ℤ) (hP : P ⊆ A.offsets tag.role tag.index)
      (hX : tag.input = action M (product T f s (s+A.earlyEnd) * A.forward f s) x)
      (hParts : ∀ a ∈ P, A.SendRole T β f s (t+a) tag ∧ A.ReceiveRole T f (t+a) d tag)
      (hNet : ∀ z, ∃ a ∈ P, dist (E.clock a) z < ρ) :
      ∃ k y tag, s < k ∧ k ≤ b ∧ A.Send T C E.clock β f s k x tag ∧
        A.Receive T E C f k d b Q y tag := by
    obtain ⟨k,y,hk,hkb,hs,hr⟩ := A.cover_tag T E C β x tag P hP
      (fun a ha => hFit a (all_of_slot _ _ (hP ha))) hX hParts
      (fun a ha => hGuard a (all_of_slot _ _ (hP ha))) hNet (hBall tag)
    exact ⟨k,y,tag,hk,hkb,hs,hr⟩
  cases hMain' : A.mainAnchors f s with
  | some anchors =>
    obtain ⟨tag,⟨j,hrole⟩,hX,hP⟩ := A.main_tags T β hβ hB hMain' hFault hMod
      (fun j idx a a' => hRightSpan (.main j) idx a a' (by simp)) hOrdSpan hExtraSpan x
    exact complete tag (A.offsets tag.role tag.index) (fun _ ha => ha) hX hP
      (fun z => by rw [hrole]; exact hMain j tag.index z)
  | none =>
    cases hleft : R.left t with
    | none =>
      cases hright : R.right B t with
      | none =>
        let idx : Fin B := ⟨0,hB⟩
        obtain ⟨S⟩ := hLeft hleft idx
        obtain ⟨tag,hrole,hidx,_,hX,hp⟩ := A.periodic_family_fields T E.clock ρ S false x
        have hsub : S.points ⊆ A.offsets tag.role tag.index := by rw [hrole,hidx]; exact S.subset
        apply complete tag S.points hsub hX _ S.net
        intro a ha
        obtain ⟨hS,hR⟩ := hp a ha
        refine ⟨by simpa [Plan.SendRole,hrole] using hS,?_⟩
        simp only [Plan.ReceiveRole,hrole]
        refine ⟨?_,hR⟩
        intro a' ha'
        have hDiv := dvd_sub (hMod .left idx a (S.subset ha)) (hMod .left idx a' (hidx ▸ ha'))
        have hSh := hRightSpan .left idx a a' (by simp) (S.subset ha) (hidx ▸ ha')
        rw [add_sub_assoc,right_reference_stable R hUnst hDiv hSh,hright]
      | some m =>
        have hRight : R.right B t ≠ none := by simp [hright]
        obtain ⟨flag,idx,z,hi,hRef,hres⟩ := A.referenceIndex_ready hB hRight
        have hflag : flag = false := by
          cases h : flag
          · rfl
          · have hh : R.left t = some z := by simpa [R,t,h] using hRef
            rw [hleft] at hh
            cases hh
        have ⟨_,hRightZ⟩ : R.left t = none ∧ R.right B t = some z := by simpa [R,t,hflag] using hRef
        have hex : ∃ i, outerSearch (A.ordinary f i) t idx.val = none := by
          by_contra! hn
          have hc : ∀ i, ∃ q, outerSearch (A.ordinary f i) t idx.val = some q := by
            intro i
            cases hh : outerSearch (A.ordinary f i) t idx.val with
            | none => exact (hn i hh).elim
            | some q => exact ⟨q,rfl⟩
          choose a ha using hc
          have hm := (A.mainAnchors_spec f s a).mpr ⟨hRight,fun h => (h hleft).elim,fun i => hi.symm ▸ ha i⟩
          rw [hMain'] at hm
          cases hm
        obtain ⟨i,hi0⟩ := hex
        obtain ⟨S⟩ := hOrd i idx hi (by change R.select B t ≠ none; simp [References.select,hleft,hright]) hi0
        obtain ⟨tag,hrole,hidx,hflag',hX,hp⟩ := A.periodic_family_fields T E.clock ρ S false x
        have hsub : S.points ⊆ A.offsets tag.role tag.index := by rw [hrole,hidx]; exact S.subset
        apply complete tag S.points hsub hX _ S.net
        intro a ha
        obtain ⟨hS,hR⟩ := hp a ha
        have hL : A.leftReferenceOK f s tag := by change if (tag.referenceLeft = true) then _ else R.left t = none; simp [hflag',hleft]
        have hRref := A.periodic_right_ref (hsub ha) hUnst (hMod tag.role tag.index)
          (fun a' ha' => hRightSpan _ _ _ _ (by rw [hrole]; simp) (hsub ha) ha')
          (fun _ => ⟨z,hRightZ,hres.trans (by rw [hidx])⟩)
        simp only [Plan.SendRole,Plan.ReceiveRole,hrole]
        exact ⟨⟨hL,hidx.symm ▸ hi0,hS⟩,⟨hRref,hR⟩⟩
    | some m =>
      have hBp : (0 : ℤ) < B := by exact_mod_cast hB
      let idx : Fin B := ⟨((m-t)%B).toNat,
        (Int.toNat_lt (Int.emod_nonneg _ hBp.ne')).mpr (Int.emod_lt_of_pos _ hBp)⟩
      have hIdx : ((idx.val : ℕ) : ℤ) = (m-t)%B := Int.toNat_of_nonneg (Int.emod_nonneg _ hBp.ne')
      have hi : A.index f s = idx.val := by
        change (R.select B t).elim 0 (fun x => (x-t)%B) = _
        simp [References.select,hleft,hIdx]
      by_cases hEmptyExtra : outerSearch (A.extra f) t idx.val = none
      · obtain ⟨S⟩ := hExtra idx hi (by change R.left t ≠ none; simp [hleft]) hEmptyExtra
        obtain ⟨tag,hrole,hidx,hflag,hX,hp⟩ := A.periodic_family_fields T E.clock ρ S true x
        have hsub : S.points ⊆ A.offsets tag.role tag.index := by rw [hrole,hidx]; exact S.subset
        apply complete tag S.points hsub hX _ S.net
        intro a ha
        obtain ⟨hS,hR⟩ := hp a ha
        have hL : A.leftReferenceOK f s tag := by
          simp only [Plan.leftReferenceOK,hflag,ite_true]
          exact ⟨m,hleft,hIdx.symm.trans (by rw [hidx])⟩
        simp only [Plan.SendRole,Plan.ReceiveRole,hrole]
        exact ⟨⟨hflag,hL,hidx.symm ▸ hEmptyExtra,hS⟩,hR⟩
      · have hRight : R.right B t ≠ none := fun h => hEmptyExtra (hEmpty _ h)
        have hex : ∃ i, outerSearch (A.ordinary f i) t idx.val = none := by
          by_contra! hn
          have hc : ∀ i, ∃ q, outerSearch (A.ordinary f i) t idx.val = some q := by
            intro i
            cases hh : outerSearch (A.ordinary f i) t idx.val with
            | none => exact (hn i hh).elim
            | some q => exact ⟨q,rfl⟩
          choose a ha using hc
          have hm := (A.mainAnchors_spec f s a).mpr
            ⟨hRight,fun _ => hi.symm ▸ hEmptyExtra,fun i => hi.symm ▸ ha i⟩
          rw [hMain'] at hm
          cases hm
        obtain ⟨i,hi0⟩ := hex
        obtain ⟨S⟩ := hOrd i idx hi (by change R.select B t ≠ none; simp [References.select,hleft]) hi0
        obtain ⟨tag,hrole,hidx,hflag,hX,hp⟩ := A.periodic_family_fields T E.clock ρ S true x
        have hsub : S.points ⊆ A.offsets tag.role tag.index := by rw [hrole,hidx]; exact S.subset
        apply complete tag S.points hsub hX _ S.net
        intro a ha
        obtain ⟨hS,hR⟩ := hp a ha
        have hL : A.leftReferenceOK f s tag := by
          simp only [Plan.leftReferenceOK,hflag,ite_true]
          exact ⟨m,hleft,hIdx.symm.trans (by rw [hidx])⟩
        have hRref : A.rightReferenceOK f (t+a) tag := by simp [Plan.rightReferenceOK,hflag]
        simp only [Plan.SendRole,Plan.ReceiveRole,hrole]
        exact ⟨⟨hL,hidx.symm ▸ hi0,hS⟩,⟨hRref,hR⟩⟩

end EpisodeOuter
end StarHeight
