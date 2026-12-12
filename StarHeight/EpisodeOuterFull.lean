module

public import StarHeight.EpisodeOuterLocality
public import StarHeight.EpisodeOuterAvailable

@[expose] public section

namespace StarHeight
namespace EpisodeOuter

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers EpisodeLocal
open scoped Classical

variable {α M W : Type*} [Monoid M] [Fintype M] [AddCommGroup W] {g B : ℕ}

omit [Fintype M] [Monoid M] [AddCommGroup W] in
theorem Plan.index_range (A : Plan α M g B) (f : ℤ → α) (s : ℤ) (hB : 0 < B) :
    0 ≤ A.index f s ∧ A.index f s < (B : ℤ) := by
  have hb : (0:ℤ) < B := by exact_mod_cast hB
  unfold Plan.index
  dsimp only
  cases (A.references f).select B (A.referenceOrigin s) with
  | none => exact ⟨le_rfl,hb⟩
  | some m => exact ⟨Int.emod_nonneg _ hb.ne',Int.emod_lt_of_pos _ hb⟩

omit [Fintype M] [Monoid M] [AddCommGroup W] in
theorem Plan.anchors_congr (A : Plan α M g B) {f f' : ℤ → α} {s : ℤ}
    (hl : (A.references f).left (A.referenceOrigin s) = (A.references f').left (A.referenceOrigin s))
    (hr : (A.references f).right B (A.referenceOrigin s) = (A.references f').right B (A.referenceOrigin s))
    (ho : ∀ i, outerSearch (A.ordinary f i) (A.referenceOrigin s) (A.index f s) =
        outerSearch (A.ordinary f' i) (A.referenceOrigin s) (A.index f' s))
    (hex : outerSearch (A.extra f) (A.referenceOrigin s) (A.index f s) =
      outerSearch (A.extra f') (A.referenceOrigin s) (A.index f' s)) :
    A.mainAnchors f s = A.mainAnchors f' s := by
  have h (p : Fin (g+1) → ℤ) :
      A.mainAnchors f s = some p ↔ A.mainAnchors f' s = some p := by
    rw [A.mainAnchors_spec f s p, A.mainAnchors_spec f' s p, hl, hr, hex]
    simp only [ho]
  cases he : A.mainAnchors f s with
  | some a => exact ((h a).mp he).symm
  | none =>
    cases he' : A.mainAnchors f' s with
    | none => rfl
    | some a =>
      have hh := (h a).mpr he'
      rw [he] at hh
      cases hh

structure Sources.FullWindows (S : Sources α g B) (E : EpisodeTerminal.Parameters α W)
    (s b : ℤ) : Prop where
  early : s ≤ s+S.earlyEnd ∧ s+S.earlyEnd+E.adjustLength ≤ b
  left : S.references.LeftVisible (s+S.lag) s b
  right : S.references.RightVisible B (s+S.lag) s b
  ordinary : ∀ i (u : Fin B), (S.ordinary i).Visible (s+S.lag) u.val s b
  extra : ∀ (u : Fin B), S.extra.Visible (s+S.lag) u.val s b

/-- The prediction and all anchor searches can be read after the early product. -/
structure Sources.SuffixWindows (S : Sources α g B) (E : EpisodeTerminal.Parameters α W)
    (s l b : ℤ) : Prop where
  early : l ≤ s+S.earlyEnd ∧ s+S.earlyEnd+E.adjustLength ≤ b
  left : S.references.LeftVisible (s+S.lag) l b
  right : S.references.RightVisible B (s+S.lag) l b
  ordinary : ∀ i (u : Fin B), (S.ordinary i).Visible (s+S.lag) u.val l b
  extra : ∀ (u : Fin B), S.extra.Visible (s+S.lag) u.val l b

theorem Sources.suffix_reads (S : Sources α g B) (T : FreeMonoid α →* M)
    (E : EpisodeTerminal.Parameters α W) (hB : 0 < B) {s l b : ℤ} {f f' : ℤ → α}
    (hV : S.SuffixWindows E s l b) (he : AgreesOn f f' l b) :
    (S.plan T E).backward f s = (S.plan T E).backward f' s ∧
      (S.plan T E).prediction f s = (S.plan T E).prediction f' s ∧
      (S.plan T E).mainAnchors f s = (S.plan T E).mainAnchors f' s := by
  let A := S.plan T E
  have hSeed : AgreesOn f f' (s+S.earlyEnd) (s+S.earlyEnd+E.adjustLength) :=
    fun x hx hx' => he x (hV.early.1.trans hx) (hx'.trans_le hV.early.2)
  have hP := S.raw.predict_congr T E hSeed
  refine ⟨congrArg Prediction.backward hP,congrArg Prediction.entries hP,?_⟩
  have hl := S.references.left_congr hV.left he
  have hr := S.references.right_congr hV.right he
  have hi : A.index f s = A.index f' s := by
    unfold Plan.index EpisodeLocal.References.select
    have hl' : (A.references f).left (A.referenceOrigin s) =
        (A.references f').left (A.referenceOrigin s) := hl
    have hr' : (A.references f).right B (A.referenceOrigin s) =
        (A.references f').right B (A.referenceOrigin s) := hr
    simp only [hl',hr']
  obtain ⟨hlo,hhi⟩ := A.index_range f s hB
  let u : Fin B := ⟨(A.index f s).toNat, (Int.toNat_lt hlo).mpr hhi⟩
  have hU : ((u.val:ℕ):ℤ) = A.index f s := Int.toNat_of_nonneg hlo
  apply A.anchors_congr hl hr
  · intro i
    rw [←hi,←hU]
    exact (S.ordinary i).search_congr (hV.ordinary i u) he
  · rw [←hi,←hU]
    exact S.extra.search_congr (hV.extra u) he

theorem Sources.full_reads (S : Sources α g B) (T : FreeMonoid α →* M)
    (E : EpisodeTerminal.Parameters α W) (hB : 0 < B) {s b : ℤ} {f f' : ℤ → α}
    (hV : S.FullWindows E s b) (he : AgreesOn f f' s b) :
    (S.plan T E).backward f s = (S.plan T E).backward f' s ∧
      (S.plan T E).prediction f s = (S.plan T E).prediction f' s ∧
      (S.plan T E).mainAnchors f s = (S.plan T E).mainAnchors f' s :=
  S.suffix_reads T E hB ⟨hV.early,hV.left,hV.right,hV.ordinary,hV.extra⟩ he

structure Sources.AnchorOrder (S : Sources α g B) (s d : ℤ) : Prop where
  first : ∀ u : Fin B, S.earlyEnd ≤ S.lag+(S.ordinary 0).center+(S.ordinary 0).left u.val
  last : ∀ u : Fin B, s+S.lag+(S.ordinary (Fin.last g)).center+
    (S.ordinary (Fin.last g)).right u.val ≤ d
  between : ∀ u : Fin B, ∀ i j, i < j →
    (S.ordinary i).center+(S.ordinary i).right u.val ≤
      (S.ordinary j).center+(S.ordinary j).left u.val

theorem Sources.anchors_order (S : Sources α g B) (T : FreeMonoid α →* M)
    (E : EpisodeTerminal.Parameters α W) (hB : 0 < B) {s d : ℤ} {f : ℤ → α}
    (h : S.AnchorOrder s d) (a : Fin (g+1) → ℤ) (ha : (S.plan T E).mainAnchors f s = some a) :
    Monotone a ∧ s+S.earlyEnd ≤ a 0 ∧ a (Fin.last g) ≤ d := by
  let A := S.plan T E
  have ha' := ((A.mainAnchors_spec f s a).mp ha).2.2
  obtain ⟨hlo,hhi⟩ := A.index_range f s hB
  let u : Fin B := ⟨(A.index f s).toNat, (Int.toNat_lt hlo).mpr hhi⟩
  have hU : ((u.val:ℕ):ℤ) = A.index f s := Int.toNat_of_nonneg hlo
  have hA (i : Fin (g+1)) :
      s+S.lag+(S.ordinary i).center+(S.ordinary i).left u.val ≤ a i ∧
        a i ≤ s+S.lag+(S.ordinary i).center+(S.ordinary i).right u.val := by
    have hh := ha' i
    rw [←hU] at hh
    have h := MarkerSearch.search_some.mp hh
    exact ⟨h.1.2.1,h.2⟩
  refine ⟨?_ ,?_ ,?_⟩
  · intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij
    · rfl
    · have he := h.between u i j hij
      have hi := (hA i).2
      have hj := (hA j).1
      omega
  · have h1 := h.first u
    have h0 := (hA 0).1
    omega
  · exact (hA _).2.trans (h.last u)

/-- The larger reference search includes every mark in an additional ordinary
window. -/
theorem Sources.extra_empty (S : Sources α g B) (T : FreeMonoid α →* M)
    (E : EpisodeTerminal.Parameters α W) (hB : (0:ℤ)<B) (hS : 0 ≤ S.references.rightSlope)
    (hMark : ∀ f, S.references.rightSource.rule.markers f = S.extra.rule.markers f)
    (hRange : ∀ u : Fin B,
      S.references.rightSource.center-S.references.rightWidth ≤ S.extra.center+S.extra.left u.val ∧
      S.extra.center+S.extra.right u.val ≤ S.references.rightSource.center+S.references.rightWidth)
    (f : ℤ → α) (t : ℤ) (u : Fin B)
    (hn : ((S.plan T E).references f).right B t = none) :
    outerSearch ((S.plan T E).extra f) t u.val = none := by
  apply MarkerSearch.search_none.mpr
  intro m hm hlo hhi
  apply (EndSearch.search_none hB hS).mp hn m
  refine ⟨?_,?_⟩
  · change m ∈ S.references.rightSource.rule.markers f
    rw [hMark]
    exact hm
  · change |m-(t+S.references.rightSource.center)| ≤
      EndSearch.width B S.references.rightSlope S.references.rightWidth (m-(t+S.references.rightSource.center))
    apply le_trans ?_ (EndSearch.width_bounds hB hS).1
    change t+S.extra.center+S.extra.left u.val ≤ m at hlo
    change m ≤ t+S.extra.center+S.extra.right u.val at hhi
    obtain ⟨hL,hR⟩ := hRange u
    exact abs_le.mpr ⟨by omega,by omega⟩

end EpisodeOuter
end StarHeight
