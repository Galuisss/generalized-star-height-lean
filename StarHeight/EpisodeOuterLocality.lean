module

public import StarHeight.EpisodeOuterSources

@[expose] public section

namespace StarHeight
namespace EpisodeOuter

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers RightRegular
open StreamShift (shift)
open scoped Classical

variable {α M W : Type*} [Monoid M] [Fintype M] [AddCommGroup W] {g B : ℕ} [NeZero g]

omit [Fintype M] in
theorem product_congr_in_bounds (T : FreeMonoid α →* M) {f f' : ℤ → α} {l r a b : ℤ}
    (h : AgreesOn f f' l r) (hL : l ≤ a) (hR : b ≤ r) :
    product T f a b = product T f' a b := by
  by_cases hab : a ≤ b
  · exact product_congr T hab (fun x hx hx' => h x (hL.trans hx) (hx'.trans_le hR))
  · have hn : (b-a).toNat = 0 := Int.toNat_of_nonpos (by omega)
    simp [product,piece,hn,WordIntervals.segment]

structure Sources.SendWindows (S : Sources α g B) (E : EpisodeTerminal.Parameters α W)
    (s k : ℤ) (role : Role g) (idx : Fin B) : Prop where
  early : s ≤ s+S.earlyEnd ∧ s+S.earlyEnd+E.adjustLength ≤ k
  left : role ≠ .left → S.references.LeftVisible (s+S.lag) s k
  ordinary : ∀ j, role = .ordinary j →
    (S.ordinary j).Visible (s+S.lag) idx.val s k
  extra : role = .extra → S.extra.Visible (s+S.lag) idx.val s k
  main : ∀ j, role = .main j → ∀ i, i.val ≤ j.val →
    (S.ordinary i).Visible (s+S.lag) idx.val s k

set_option maxHeartbeats 1000000 in
theorem Sources.send_congr (S : Sources α g B) (T : FreeMonoid α →* M)
    (E : EpisodeTerminal.Parameters α W) (C : ClockTests (Tag M g B) W)
    (β : (Fin g → Entry M) → V M) {f f' : ℤ → α} {s k : ℤ} {x : V M} {tag : Tag M g B}
    (hvis : S.SendWindows E s k tag.role tag.index) (he : AgreesOn f f' s k)
    (h : (S.plan T E).Send T C E.clock β f s k x tag) :
    (S.plan T E).Send T C E.clock β f' s k x tag := by
  let A := S.plan T E
  let t := s+S.lag
  have hSeed : AgreesOn f f' (s+S.earlyEnd) (s+S.earlyEnd+E.adjustLength) :=
    fun i h₀ h₁ => he i (hvis.early.1.trans h₀) (h₁.trans_le hvis.early.2)
  have hp := S.raw.predict_congr T E hSeed
  have hfwd : A.forward f s = A.forward f' s := congrArg Prediction.forward hp
  have hbwd : A.backward f s = A.backward f' s := congrArg Prediction.backward hp
  have hpred : A.prediction f s = A.prediction f' s := congrArg Prediction.entries hp
  have hEarly : s+S.earlyEnd ≤ k := by have := hvis.early.2; omega
  have hPre : product T f s (s+S.earlyEnd) = product T f' s (s+S.earlyEnd) :=
    product_congr_in_bounds T he le_rfl hEarly
  have hPeriod : A.PeriodicInput T f s k tag → A.PeriodicInput T f' s k tag := by
    unfold Plan.PeriodicInput
    have hProd : product T f (s+A.earlyEnd) k = product T f' (s+A.earlyEnd) k :=
      product_congr_in_bounds T he hvis.early.1 le_rfl
    rw [hbwd,hProd]
    exact id
  have hLeft (hn : tag.role ≠ .left) :
      A.leftReferenceOK f s tag → A.leftReferenceOK f' s tag := by
    unfold Plan.leftReferenceOK
    dsimp only
    have h := S.references.left_congr (hvis.left hn) he
    change (A.references f).left (A.referenceOrigin s) = (A.references f').left (A.referenceOrigin s) at h
    rw [h]
    exact id
  obtain ⟨hslot,hX,hc,hRole⟩ := h
  refine ⟨hslot,?_ ,hc,?_⟩
  · change tag.input = action M (product T f' s (s+S.earlyEnd) * A.forward f' s) x
    rw [←hfwd,←hPre]
    exact hX
  · change A.SendRole T β f' s k tag
    cases hr : tag.role with
    | left =>
      simp only [Plan.SendRole,hr] at hRole ⊢
      exact hPeriod hRole
    | extra =>
      simp only [Plan.SendRole,hr] at hRole ⊢
      obtain ⟨hflag,hL,ho,hP⟩ := hRole
      have hC : outerSearch (A.extra f) (A.referenceOrigin s) tag.index.val =
          outerSearch (A.extra f') (A.referenceOrigin s) tag.index.val :=
        S.extra.search_congr (hvis.extra hr) he
      exact ⟨hflag,hLeft (by rw [hr]; simp) hL,hC.symm.trans ho,hPeriod hP⟩
    | ordinary j =>
      simp only [Plan.SendRole,hr] at hRole ⊢
      obtain ⟨hL,ho,hP⟩ := hRole
      have hC : outerSearch (A.ordinary f j) (A.referenceOrigin s) tag.index.val =
          outerSearch (A.ordinary f' j) (A.referenceOrigin s) tag.index.val :=
        (S.ordinary j).search_congr (hvis.ordinary j hr) he
      exact ⟨hLeft (by rw [hr]; simp) hL,hC.symm.trans ho,hPeriod hP⟩
    | main j =>
      simp only [Plan.SendRole,hr] at hRole ⊢
      obtain ⟨hL,⟨H⟩⟩ := hRole
      have hRead (i : Fin (g+1)) (hi : i.val ≤ j.val) :
          outerSearch (A.ordinary f' i) (A.referenceOrigin s) tag.index.val = some (H.anchors i) :=
        ((S.ordinary i).search_congr (hvis.main j hr i hi) he).symm.trans (H.read i hi)
      have hBounds (i : Fin (g+1)) (hi : i.val ≤ j.val) : s ≤ H.anchors i ∧ H.anchors i ≤ k :=
        (S.ordinary i).search_bounds (hvis.main j hr i hi) (H.read i hi)
      refine ⟨hLeft (by rw [hr]; simp) hL,⟨H.anchors,hRead,?_,?_,?_,H.certificate,H.output⟩⟩
      · have hz : (0 : Fin (g+1)).val ≤ j.val := Nat.zero_le _
        have hs : product T f (s+A.earlyEnd) (H.anchors 0) =
            product T f' (s+A.earlyEnd) (H.anchors 0) :=
          product_congr_in_bounds T he hvis.early.1 (hBounds 0 hz).2
        rw [←hbwd,←hs]
        exact H.left
      · intro i hi
        have h₁ : i.castSucc.val ≤ j.val := hi.le
        have h₂ : i.succ.val ≤ j.val := hi
        exact (H.actual i hi).trans (product_congr_in_bounds T he (hBounds i.castSucc h₁).1
          (hBounds i.succ h₂).2)
      · simpa only [← hpred] using H.prediction

structure Sources.ReceiveWindows (S : Sources α g B) (E : EpisodeTerminal.Parameters α W)
    (k d b : ℤ) (role : Role g) (idx : Fin B) : Prop where
  range : k ≤ d ∧ d ≤ b
  occupied : (S.offsets role idx).Nonempty
  adjust_bound : (E.adjustLength : ℤ) ≤ 2*E.scale.width
  guards : ∀ a ∈ S.raw.allOffsets (M := Unit),
    E.HeadVisible (k-S.lag-a) k b
  ref : role ≠ .extra → ∀ a ∈ S.offsets role idx, S.references.RightVisible B (k-a) k b
  ordinary : ∀ j, role = .main j → ∀ a ∈ S.offsets role idx, ∀ i, j.val < i.val →
    (S.ordinary i).Visible (k-a) idx.val k b
  extra : (∃ j, role = .main j) → ∀ a ∈ S.offsets role idx,
    S.extra.Visible (k-a) idx.val k b

omit [NeZero g] in
set_option maxHeartbeats 1000000 in
theorem Sources.receive_congr (S : Sources α g B) (T : FreeMonoid α →* M)
    (E : EpisodeTerminal.Parameters α W) (C : ClockTests (Tag M g B) W)
    (H : E.Bounds) {f f' : ℤ → α} {k d b Q : ℤ} {y : V M} {tag : Tag M g B}
    (hvis : S.ReceiveWindows E k d b tag.role tag.index) (he : AgreesOn f f' k b)
    (h : (S.plan T E).Receive T E C f k d b Q y tag) :
    (S.plan T E).Receive T E C f' k d b Q y tag := by
  let A := S.plan T E
  have hTail : product T f d b = product T f' d b :=
    product_congr_in_bounds T he hvis.range.1 le_rfl
  have hPeriod : Plan.PeriodicOutput T f k d tag → Plan.PeriodicOutput T f' k d tag := by
    unfold Plan.PeriodicOutput
    rw [product_congr_in_bounds T he le_rfl hvis.range.2]
    exact id
  have hRight (hne : tag.role ≠ .extra) (a : ℤ) (ha : a ∈ A.offsets tag.role tag.index) :
      (A.references f).right B (k-a) = (A.references f').right B (k-a) :=
    S.references.right_congr (hvis.ref hne a ha) he
  have hRRef (hne : tag.role ≠ .extra) :
      A.rightReferenceOK f k tag → A.rightReferenceOK f' k tag := by
    unfold Plan.rightReferenceOK
    split_ifs
    · exact id
    · rintro ⟨m,hm,ha⟩
      exact ⟨m,hm,fun a ha' => (hRight hne a ha').symm.trans (ha a ha')⟩
  obtain ⟨hg,hy,hclk,hr⟩ := h
  refine ⟨?_ ,by rw [←hTail]; exact hy,hclk,?_⟩
  · intro a ha
    have hV : E.HeadVisible (A.hypothesis k a) k b := hvis.guards a ha
    exact E.regularRead_congr_success H hV hvis.adjust_bound he (hg a ha)
  · change A.ReceiveRole T f' k d tag
    cases hrole : tag.role with
    | left =>
      simp only [Plan.ReceiveRole,hrole] at hr ⊢
      refine ⟨fun a ha => ?_,hPeriod hr.2⟩
      exact (hRight (by rw [hrole]; simp) a (hrole.symm ▸ ha)).symm.trans (hr.1 a ha)
    | extra =>
      simp only [Plan.ReceiveRole,hrole] at hr ⊢
      exact hPeriod hr
    | ordinary i =>
      simp only [Plan.ReceiveRole,hrole] at hr ⊢
      exact ⟨hRRef (by rw [hrole]; simp) hr.1,hPeriod hr.2⟩
    | main j =>
      simp only [Plan.ReceiveRole,hrole] at hr ⊢
      obtain ⟨hRef,⟨M⟩⟩ := hr
      have hRead (a : ℤ) (ha : a ∈ A.offsets tag.role tag.index) (i : Fin (g+1))
          (hi : j.val < i.val) :
          outerSearch (A.ordinary f' i) (k-a) tag.index.val = some (M.anchors i) :=
        ((S.ordinary i).search_congr (hvis.ordinary j hrole a ha i hi) he).symm.trans (M.read a ha i hi)
      have hBounds (a : ℤ) (ha : a ∈ A.offsets tag.role tag.index) (i : Fin (g+1))
          (hi : j.val < i.val) : k ≤ M.anchors i ∧ M.anchors i ≤ b :=
        (S.ordinary i).search_bounds (hvis.ordinary j hrole a ha i hi) (M.read a ha i hi)
      obtain ⟨a,ha⟩ := hvis.occupied
      refine ⟨hRRef (by rw [hrole]; simp) hRef,⟨M.anchors,hRead,?_,?_,?_⟩⟩
      · have hprod : product T f (M.anchors (Fin.last g)) d =
            product T f' (M.anchors (Fin.last g)) d := by
          exact product_congr_in_bounds T he (hBounds a ha (Fin.last g) j.isLt).1 hvis.range.2
        rw [←hprod]
        exact M.right
      · intro i hi
        have hprod : product T f (M.anchors i.castSucc) (M.anchors i.succ) =
            product T f' (M.anchors i.castSucc) (M.anchors i.succ) := by
          apply product_congr_in_bounds T he
          · exact (hBounds a ha i.castSucc hi).1
          · exact (hBounds a ha i.succ (Nat.lt_succ_of_lt hi)).2
        exact (M.actual i hi).trans hprod
      · intro hflag a ha
        have hc : outerSearch (A.extra f) (k-a) tag.index.val =
            outerSearch (A.extra f') (k-a) tag.index.val :=
          S.extra.search_congr (hvis.extra ⟨j,hrole⟩ a ha) he
        exact fun h => M.extra_present hflag a ha (hc.trans h)


omit [NeZero g] in
set_option maxHeartbeats 1000000 in
/-- The receiving factor is covariant when its physical realization is shifted. -/
theorem Sources.receive_translate (S : Sources α g B) (T : FreeMonoid α →* M)
    (E : EpisodeTerminal.Parameters α W) (C : ClockTests (Tag M g B) W)
    (hB : (0 : ℤ) < B) (hSlope : 0 ≤ S.references.rightSlope)
    (hnorm : ∀ v s a, E.normalize (shift v a) (s+a) = E.normalize v s+a)
    (hadj : ∀ v v' a, E.adjustment (shift v a) (shift v' a) = E.adjustment v v')
    {f : ℤ → α} {k d b Q : ℤ} {y : V M} {tag : Tag M g B}
    (h : (S.plan T E).Receive T E C f k d b Q y tag) (a : ℤ) :
    (S.plan T E).Receive T E C (shift f a) (k+a) (d+a) (b+a) (Q+a) y tag := by
  let A := S.plan T E
  have hk (p : ℤ) : k+a-p=k-p+a := by ring
  have hR (p : ℤ) :
      (A.references (shift f a)).right B (k+a-p) =
        ((A.references f).right B (k-p)).map (·+a) := by
    rw [hk]
    exact S.references.right_translate f B (k-p) a hB hSlope
  have hRRef : A.rightReferenceOK f k tag → A.rightReferenceOK (shift f a) (k+a) tag := by
    unfold Plan.rightReferenceOK
    split_ifs
    · exact id
    · rintro ⟨m,hm,hp⟩
      refine ⟨m+a,?_ ,?_⟩
      · rwa [add_sub_add_right_eq_sub]
      · intro p h'
        rw [hR,hp p h']
        rfl
  have hPeriod : Plan.PeriodicOutput T f k d tag → Plan.PeriodicOutput T (shift f a) (k+a) (d+a) tag := by
    simp only [Plan.PeriodicOutput, StreamShift.product]
    exact id
  obtain ⟨hG,hy,hClock,hRole⟩ := h
  refine ⟨?_ ,by simpa only [StreamShift.product] using hy,?_,?_⟩
  · intro p hp
    have hh : A.hypothesis (k+a) p=A.hypothesis k p+a := by unfold Plan.hypothesis; ring
    rw [hh,E.regularRead_translate f (A.hypothesis k p) a hnorm hadj,hG p hp]
    rfl
  · rwa [add_sub_add_right_eq_sub]
  · change A.ReceiveRole T (shift f a) (k+a) (d+a) tag
    cases hr : tag.role with
    | left =>
      simp only [Plan.ReceiveRole,hr] at hRole ⊢
      refine ⟨fun p hp => ?_,hPeriod hRole.2⟩
      rw [hR,hRole.1 p hp]
      rfl
    | extra =>
      simp only [Plan.ReceiveRole,hr] at hRole ⊢
      exact hPeriod hRole
    | ordinary i =>
      simp only [Plan.ReceiveRole,hr] at hRole ⊢
      exact ⟨hRRef hRole.1,hPeriod hRole.2⟩
    | main j =>
      simp only [Plan.ReceiveRole,hr] at hRole ⊢
      obtain ⟨hRef,⟨M⟩⟩ := hRole
      refine ⟨hRRef hRef,⟨(fun i => M.anchors i+a),?_,?_,?_,?_⟩⟩
      · intro p hp i hi
        have hh : outerSearch (A.ordinary (shift f a) i) (k+a-p) tag.index.val =
            (outerSearch (A.ordinary f i) (k-p) tag.index.val).map (·+a) := by
          rw [hk]
          exact (S.ordinary i).search_translate f (k-p) tag.index.val a
        rw [hh, M.read p hp i hi]
        rfl
      · simpa only [StreamShift.product] using M.right
      · intro i hi
        simpa only [StreamShift.product] using M.actual i hi
      · intro hflag p hp
        have hh : outerSearch (A.extra (shift f a)) (k+a-p) tag.index.val =
            (outerSearch (A.extra f) (k-p) tag.index.val).map (·+a) := by
          rw [hk]
          exact S.extra.search_translate f (k-p) tag.index.val a
        rw [hh]
        exact fun h => M.extra_present hflag p hp ((StreamShift.map_none a _).mp h)

end EpisodeOuter
end StarHeight
