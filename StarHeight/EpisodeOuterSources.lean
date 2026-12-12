module

public import StarHeight.EpisodePrediction
public import StarHeight.EpisodeTerminalShift

@[expose] public section

namespace StarHeight
namespace EpisodeOuter

open OAI.GeneralizedStarHeight LocalMarkers StreamShift EpisodeLocal
open scoped Classical

variable {α : Type*}

structure SearchSource (α : Type*) where
  d : ℕ
  K : ℕ
  rule : LocalMarkers.Rule α d K
  center : ℤ
  left : ℤ → ℤ
  right : ℤ → ℤ
  span : ℤ
  extension : ℤ

def SearchSource.window (D : SearchSource α) (f : ℤ → α) : Window where
  markers := D.rule.markers f
  center := D.center
  left := D.left
  right := D.right
  span := D.span
  extension := D.extension

def SearchSource.Visible (D : SearchSource α) (t u l r : ℤ) : Prop :=
  l ≤ t+D.center+D.left u-D.rule.r ∧ t+D.center+D.right u+D.rule.r ≤ r

theorem SearchSource.search_congr (D : SearchSource α) {t u l r : ℤ} {f f' : ℤ → α}
    (hvis : D.Visible t u l r) (h : AgreesOn f f' l r) :
    outerSearch (D.window f) t u = outerSearch (D.window f') t u := by
  apply MarkerSearch.search_congr
  intro m hlo hhi
  change t+D.center+D.left u ≤ m at hlo
  change m ≤ t+D.center+D.right u at hhi
  apply D.rule.locality f f' m
  intro x hx hx'
  exact h x (by have := hvis.1; omega) (by have := hvis.2; omega)

theorem SearchSource.search_bounds (D : SearchSource α) {t u l r x : ℤ} {f : ℤ → α}
    (hvis : D.Visible t u l r) (hx : outerSearch (D.window f) t u = some x) :
    l ≤ x ∧ x ≤ r := by
  have hrad : 0 ≤ D.rule.r := (Int.natCast_nonneg _).trans D.rule.radius_ge
  obtain ⟨⟨_, hlo, _⟩, hhi⟩ := MarkerSearch.search_some.mp hx
  change t+D.center+D.left u ≤ x at hlo
  change x ≤ t+D.center+D.right u at hhi
  obtain ⟨hL,hR⟩ := hvis
  omega

theorem SearchSource.search_translate (D : SearchSource α) (f : ℤ → α) (t u a : ℤ) :
    outerSearch (D.window (shift f a)) (t+a) u =
      (outerSearch (D.window f) t u).map (·+a) := by
  unfold outerSearch
  simp only [SearchSource.window, show t+a+D.center+D.left u=t+D.center+D.left u+a by ring,
    show t+a+D.center+D.right u=t+D.center+D.right u+a by ring]
  exact marker_search a (markers D.rule f a) _ _

structure ReferenceSource (α : Type*) where
  leftSource : SearchSource α
  rightSource : SearchSource α
  rightWidth : ℤ
  rightSlope : ℤ
  rightSpan : ℤ

def ReferenceSource.references (D : ReferenceSource α) (f : ℤ → α) : References where
  leftMarkers := D.leftSource.rule.markers f
  leftCenter := D.leftSource.center
  leftSpacing := D.leftSource.d
  rightMarkers := D.rightSource.rule.markers f
  rightCenter := D.rightSource.center
  rightWidth := D.rightWidth
  rightSlope := D.rightSlope
  rightSpacing := D.rightSource.d
  rightSpan := D.rightSpan

def ReferenceSource.LeftVisible (D : ReferenceSource α) (t l r : ℤ) : Prop :=
  l ≤ t+D.leftSource.center-D.leftSource.d-D.leftSource.rule.r ∧
    t+D.leftSource.center+D.leftSource.d+D.leftSource.rule.r ≤ r

def ReferenceSource.RightVisible (D : ReferenceSource α) (B t l r : ℤ) : Prop :=
  let range := D.rightWidth+(B-1)*D.rightSlope
  l ≤ t+D.rightSource.center-range-D.rightSource.rule.r ∧
    t+D.rightSource.center+range+D.rightSource.rule.r ≤ r

theorem ReferenceSource.left_congr (D : ReferenceSource α) {t l r : ℤ} {f f' : ℤ → α}
    (hvis : D.LeftVisible t l r) (h : AgreesOn f f' l r) :
    (D.references f).left t = (D.references f').left t := by
  apply MarkerSearch.search_congr
  intro m hm hm'
  change t+D.leftSource.center-D.leftSource.d ≤ m at hm
  change m ≤ t+D.leftSource.center+D.leftSource.d at hm'
  apply D.leftSource.rule.locality f f' m
  obtain ⟨hL,hR⟩ := hvis
  intro x hx hx'
  exact h x (by omega) (by omega)

theorem ReferenceSource.right_congr (D : ReferenceSource α) {B t l r : ℤ} {f f' : ℤ → α}
    (hvis : D.RightVisible B t l r) (h : AgreesOn f f' l r) :
    (D.references f).right B t = (D.references f').right B t := by
  apply EndSearch.search_local D.rightSource.rule
  intro x hx hx'
  exact h x (hvis.1.trans hx) (hx'.trans_le hvis.2)

theorem ReferenceSource.left_translate (D : ReferenceSource α) (f : ℤ → α) (t a : ℤ) :
    (D.references (shift f a)).left (t+a) = ((D.references f).left t).map (·+a) := by
  unfold References.left
  simp only [ReferenceSource.references,
    show t+a+D.leftSource.center-D.leftSource.d=t+D.leftSource.center-D.leftSource.d+a by ring,
    show t+a+D.leftSource.center+D.leftSource.d=t+D.leftSource.center+D.leftSource.d+a by ring]
  exact marker_search a (markers D.leftSource.rule f a) _ _

theorem ReferenceSource.right_translate (D : ReferenceSource α) (f : ℤ → α) (B t a : ℤ)
    (hB : 0 < B) (hS : 0 ≤ D.rightSlope) :
    (D.references (shift f a)).right B (t+a) = ((D.references f).right B t).map (·+a) := by
  unfold References.right
  simp only [ReferenceSource.references, show t+a+D.rightSource.center=t+D.rightSource.center+a by ring]
  exact end_search a (markers D.rightSource.rule f a) hB hS _ _

structure Sources (α : Type*) (g B : ℕ) where
  earlyEnd : ℤ
  lag : ℤ
  references : ReferenceSource α
  ordinary : Fin (g+1) → SearchSource α
  extra : SearchSource α
  offsets : Role g → Fin B → Finset ℤ

variable {M W : Type*} [Monoid M] [Fintype M] [AddCommGroup W] {g B : ℕ}

def Sources.raw (S : Sources α g B) : Plan α M g B where
  earlyEnd := S.earlyEnd
  lag := S.lag
  references := S.references.references
  ordinary := fun f i => (S.ordinary i).window f
  extra := S.extra.window
  offsets := S.offsets
  forward := fun _ _ => 1
  backward := fun _ _ => 1
  prediction := fun _ _ _ => 1

noncomputable def Sources.plan (S : Sources α g B) (T : FreeMonoid α →* M)
    (E : EpisodeTerminal.Parameters α W) : Plan α M g B :=
  S.raw.withPredictions T E

theorem Sources.patch (S : Sources α g B) (T : FreeMonoid α →* M)
    (E : EpisodeTerminal.Parameters α W) (H : E.Bounds) (f : ℤ → α) (s d : ℤ)
    (hLen : Fintype.card M * E.searches.d ≤ E.adjustLength)
    (hBefore : s+S.earlyEnd+E.adjustLength ≤ d) :
    (S.plan T E).forward f s * (S.plan T E).backward f s * WordIntervals.product T f (s+S.earlyEnd) d =
      WordIntervals.product T f (s+S.earlyEnd) d :=
  S.raw.predict_absorbed T E H f s d hLen hBefore

end EpisodeOuter
end StarHeight
