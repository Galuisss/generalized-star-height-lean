module

public import StarHeight.EpisodeOuterReads
public import StarHeight.EpisodeClockRational

@[expose] public section

namespace StarHeight
namespace EpisodeOuter

open OAI.GeneralizedStarHeight RightRegular WordIntervals EpisodeLocal
open scoped Classical

variable {α M W : Type*} [Monoid M] [Fintype M] [AddCommGroup W] {g B : ℕ}

theorem outerSearch_stable (S : Window) {t u v : ℤ}
    (h : ¬ S.Fault t u) (hv : |v| ≤ S.span) :
    outerSearch S (t+v) u = outerSearch S t u := by
  by_contra hn
  apply h
  left
  refine ⟨v,hv,?_⟩
  unfold outerSearch at hn
  have hL : t + v + S.center + S.left u = t+S.center+S.left u+v := by ring
  have hR : t + v + S.center + S.right u =
      t+S.center+S.left u+(S.right u-S.left u)+v := by ring
  rw [hL,hR] at hn
  intro he
  apply hn
  rw [← he]
  congr 1
  ring

omit [Monoid M] [Fintype M] in
theorem Plan.guard_at_cut (A : Plan α M g B) (E : EpisodeTerminal.Parameters α W)
    (H : E.Bounds) {f : ℤ → α} {s b Q a : ℤ} {role : Role g}
    {idx : Fin B} (hpos : a ∈ A.offsets role idx) (hmod : ∀ a ∈ A.allOffsets, E.searches.B ∣ a)
    (hspan : ∀ a ∈ A.allOffsets, ∀ a' ∈ A.allOffsets, |a-a'| ≤ E.span)
    (hover : (E.searches.d : ℤ)^2 + E.span ≤ E.searches.K)
    (hnorm : ∀ v u, E.scale.modulus ∣ E.normalize v u-u)
    (hhead : ¬ E.headFault f s) (hend : ¬ (E.evaluate f s).endFault)
    (hreg : E.regularRead f s = some (Q,b)) :
    A.receiverGuard E f (A.referenceOrigin s+a) b Q := by
  intro a' ha'
  have ha : a ∈ A.allOffsets := Finset.mem_biUnion.mpr ⟨(role,idx), Finset.mem_univ _, hpos⟩
  let t := A.hypothesis (A.referenceOrigin s+a) a'
  have ht : t-s=a-a' := by dsimp [t,Plan.hypothesis,Plan.referenceOrigin]; ring
  have hdiv : E.searches.B ∣ t-s := ht ▸ dvd_sub (hmod a ha) (hmod a' ha')
  have hsp : |t-s| ≤ E.span := ht ▸ hspan a ha a' ha'
  have hcent : |E.center s-E.center t| = |t-s| := by
    have h : E.center s-E.center t = s-t := by dsimp [EpisodeTerminal.Parameters.center]; ring
    rw [h, abs_sub_comm]
  have hOv : (E.searches.d : ℤ)^2 ≤ E.searches.K - |E.center s-E.center t| := by
    rw [hcent]
    omega
  exact E.regularRead_shift_good H hdiv hsp hOv hnorm hhead hend hreg

omit [Monoid M] [Fintype M] in
theorem Plan.referenceIndex_ready (A : Plan α M g B) {f : ℤ → α} {s : ℤ}
    (hB : 0 < B) (hR : (A.references f).right B (A.referenceOrigin s) ≠ none) :
    ∃ (flag : Bool) (idx : Fin B) (m : ℤ),
      A.index f s = idx.val ∧
      (if flag then (A.references f).left (A.referenceOrigin s) = some m
       else (A.references f).left (A.referenceOrigin s) = none ∧
         (A.references f).right B (A.referenceOrigin s) = some m) ∧
      (m-A.referenceOrigin s)%B = idx.val := by
  let t := A.referenceOrigin s
  let R := A.references f
  have hB0 : (0 : ℤ) < B := by exact_mod_cast hB
  let idx (m : ℤ) : Fin B :=
    ⟨((m-t)%B).toNat, (Int.toNat_lt (Int.emod_nonneg _ hB0.ne')).mpr (Int.emod_lt_of_pos _ hB0)⟩
  have hval (m) : ((idx m).val : ℤ) = (m-t)%B := Int.toNat_of_nonneg (Int.emod_nonneg _ hB0.ne')
  cases hL : R.left t with
  | none =>
    cases hr : R.right B t with
    | none => exact (hR hr).elim
    | some m =>
      refine ⟨false,idx m,m,?_,by simp,(hval m).symm⟩
      change (R.select B t).elim 0 (fun m => (m-t)%B) = _
      simp [EpisodeLocal.References.select,hL,hr,hval]
  | some m =>
    refine ⟨true,idx m,m,?_,by simp,(hval m).symm⟩
    change (R.select B t).elim 0 (fun m => (m-t)%B) = _
    simp [EpisodeLocal.References.select,hL,hval]

variable [NeZero g]

set_option maxHeartbeats 800000 in
/-- In a main role, the choice of a coordinate line fixes a tag for every cut in its role. -/
theorem Plan.main_tags (A : Plan α M g B) (T : FreeMonoid α →* M)
    (β : (Fin g → Entry M) → V M) (hβ : ∀ d x, ∃ i : Fin g, ∀ m,
      action M (actualProduct (Function.update d i m)) x + β (Function.update d i m) =
        action M (actualProduct d) x + β d)
    {f : ℤ → α} {s d : ℤ} {anchors : Fin (g+1) → ℤ} (hB : 0 < B)
    (ha : A.mainAnchors f s = some anchors)
    (hFault : ¬ EpisodeLocal.Fault (A.references f) (A.ordinary f) (A.extra f) B (A.referenceOrigin s))
    (hMod : ∀ r idx a, a ∈ A.offsets r idx → (B : ℤ) ∣ a)
    (hRightSpan : ∀ j idx a a', a ∈ A.offsets (.main j) idx → a' ∈ A.offsets (.main j) idx →
      |a-a'| ≤ (A.references f).rightSpan)
    (hOrdSpan : ∀ j i idx a a', a ∈ A.offsets (.main j) idx → a' ∈ A.offsets (.main j) idx →
      |a-a'| ≤ (A.ordinary f i).span)
    (hExtraSpan : ∀ j idx a a', a ∈ A.offsets (.main j) idx → a' ∈ A.offsets (.main j) idx →
      |a-a'| ≤ (A.extra f).span)
    (x : V M) :
    ∃ tag : Tag M g B,
      (∃ j, tag.role = .main j) ∧
      tag.input = action M (product T f s (s+A.earlyEnd) * A.forward f s) x ∧
      ∀ a ∈ A.offsets tag.role tag.index,
        A.SendRole T β f s (A.referenceOrigin s+a) tag ∧
        A.ReceiveRole T f (A.referenceOrigin s+a) d tag := by
  let R := A.references f
  let t := A.referenceOrigin s
  let F := A.products T f s d anchors
  obtain ⟨hHasRight,hHasExtra,hOrd⟩ := (A.mainAnchors_spec f s anchors).mp ha
  obtain ⟨flag,idx,m,hi,hRef,hres⟩ := A.referenceIndex_ready hB hHasRight
  let X := action M (product T f s (s+A.earlyEnd) * A.forward f s) x
  let XA := action M F.head X
  obtain ⟨j,hj⟩ := hβ F.entries XA
  let Y₀ := action M (actualProduct F.entries) XA + β F.entries
  let tag : Tag M g B := ⟨.main j,flag,idx,X,action M F.tail Y₀,Y₀,F.head,F.tail,F.entries⟩
  refine ⟨tag,⟨j,rfl⟩,rfl,?_⟩
  intro a has
  let k := t+a
  have hRef₁ : R.select B t = some m := by
    cases hf : flag
    · have he : R.left t = none ∧ R.right B t = some m := by simpa [R,t,hf] using hRef
      simp [References.select,he.1,he.2]
    · have he : R.left t = some m := by simpa [R,t,hf] using hRef
      simp [References.select,he]
  have hL : A.leftReferenceOK f s tag := by
    cases hf : flag
    · have he : R.left t = none ∧ R.right B t = some m := by simpa [R,t,hf] using hRef
      simpa [Plan.leftReferenceOK, tag, hf, R,t] using he.1
    · have he : R.left t = some m := by simpa [R,t,hf] using hRef
      have hx : ∃ m', R.left t = some m' ∧ (m'-t)%B = idx.val := ⟨m,he,hres⟩
      simpa [Plan.leftReferenceOK, tag, hf,R,t] using hx
  have hR : A.rightReferenceOK f k tag := by
    unfold Plan.rightReferenceOK
    change if flag = true then True else ∃ q : ℤ, (q-k)%B=idx.val ∧
      ∀ a' ∈ A.offsets (.main j) idx, R.right B (k-a') = some q
    cases hf : flag
    · have he : R.left t = none ∧ R.right B t = some m := by simpa [R,t,hf] using hRef
      simp only [Bool.false_eq_true, ite_false]
      refine ⟨m,?_,?_⟩
      · rw [←hres]
        apply Int.modEq_iff_dvd.mpr
        convert hMod (.main j) idx a has using 1
        dsimp [k]
        ring
      · intro a' ha'
        have hsh := hRightSpan j idx a a' has ha'
        have hdiv := dvd_sub (hMod (.main j) idx a has) (hMod (.main j) idx a' ha')
        have hs : R.right B (t+(a-a')) = some m := by
          by_contra hn
          apply hFault
          refine Or.inl ⟨a-a', hdiv,hsh,?_⟩
          intro h
          have hh : R.right B t = R.right B (t+(a-a')) := by
            simpa only [References.right, add_right_comm t (a-a') R.rightCenter] using h
          exact hn (hh.symm.trans he.2)
        simpa only [k, add_sub_assoc] using hs
    · simp
  refine ⟨⟨hL, ⟨?_⟩⟩, ⟨hR,⟨?_⟩⟩⟩
  · exact ⟨anchors, fun i _ => hi ▸ hOrd i, rfl, fun i _ => rfl, fun i _ => rfl, hj, rfl⟩
  · refine ⟨anchors, ?_, rfl, fun i _ => rfl, ?_⟩
    · intro a' ha' i _
      have hf : ¬ (A.ordinary f i).Fault t idx.val := by
        intro hf
        exact hFault (Or.inr ⟨m,hRef₁,Or.inl ⟨i, hres.symm ▸ hf⟩⟩)
      have hs := outerSearch_stable (A.ordinary f i) hf (hOrdSpan j i idx a a' has ha')
      have hA := hi ▸ hOrd i
      simpa only [k, add_sub_assoc] using hs.trans hA
    · intro hflag a' ha'
      have hf' : flag = true := hflag
      have hLeft : R.left t = some m := by simpa [hf', R,t] using hRef
      have hn : R.left t ≠ none := by simp [hLeft]
      have hf : ¬ (A.extra f).Fault t idx.val := by
        intro hf
        exact hFault (Or.inr ⟨m,hRef₁,Or.inr ⟨hn, hres.symm ▸ hf⟩⟩)
      have he := outerSearch_stable (A.extra f) hf (hExtraSpan j idx a a' has ha')
      have hh := hHasExtra hn
      rw [hi] at hh
      change outerSearch (A.extra f) (t+a-a') idx.val ≠ none
      rw [add_sub_assoc, he]
      exact hh


variable {W : Type*} [AddCommGroup W] [MetricSpace W]

/-- The net picks a clock-compatible cut from a family on which the tag is fixed. -/
theorem Plan.cover_tag (A : Plan α M g B) (T : FreeMonoid α →* M)
    (E : EpisodeTerminal.Parameters α W) (C : ClockTests (Tag M g B) W)
    (β : (Fin g → Entry M) → V M) {f : ℤ → α} {s d b Q : ℤ} (x : V M)
    (tag : Tag M g B) (P : Finset ℤ) (hP : P ⊆ A.offsets tag.role tag.index)
    (hFit : ∀ a ∈ P, s < A.referenceOrigin s+a ∧ A.referenceOrigin s+a ≤ b)
    (hX : tag.input = action M (product T f s (s+A.earlyEnd) * A.forward f s) x)
    (hParts : ∀ a ∈ P, A.SendRole T β f s (A.referenceOrigin s+a) tag ∧
      A.ReceiveRole T f (A.referenceOrigin s+a) d tag)
    (hGuard : ∀ a ∈ P, A.receiverGuard E f (A.referenceOrigin s+a) b Q)
    {ρ : ℝ} (hNet : ∀ z, ∃ a ∈ P, dist (E.clock a) z < ρ)
    (hBall : ∃ c, ∀ z, dist z c < ρ → z ∈ C.send tag ∧
      E.clock (Q - A.referenceOrigin s) - z ∈ C.receive tag) :
    ∃ k y, s < k ∧ k ≤ b ∧ A.Send T C E.clock β f s k x tag ∧ A.Receive T E C f k d b Q y tag := by
  obtain ⟨c,hc⟩ := hBall
  obtain ⟨a,ha,hac⟩ := hNet c
  obtain ⟨hI,hJ⟩ := hc (E.clock a) hac
  obtain ⟨hS,hR⟩ := hParts a ha
  let k := A.referenceOrigin s+a
  refine ⟨k,action M (product T f d b) tag.output,(hFit a ha).1,(hFit a ha).2,
    ⟨⟨a,hP ha,rfl⟩,hX,?_,hS⟩,⟨hGuard a ha,rfl,?_,hR⟩⟩
  · simpa [k] using hI
  · have h : Q-k = Q-A.referenceOrigin s-a := by dsimp [k]; ring
    rwa [h,map_sub]

end EpisodeOuter
end StarHeight
