module

public import StarHeight.HeadContest

/-! Reading a base at a displaced head, before the disagreement search. -/
@[expose] public section

open OAI.GeneralizedStarHeight LocalMarkers StreamShift
open scoped Classical
namespace StarHeight.EpisodeTerminal

variable {α W : Type*} [AddCommGroup W] (A : Parameters α W) {f f' : ℤ → α} {l b s : ℤ}

theorem Parameters.headBase_congr (he : AgreesOn f f' l b)
    (hv : A.searches.Visible l b (A.center s))
    (hl : l ≤ A.center s - (A.searches.d + (A.searches.B - 1) * A.searches.S) + A.auxiliary)
    (hr : A.center s + (A.searches.d + (A.searches.B - 1) * A.searches.S) +
      A.auxiliary + A.adjustLength ≤ b) : A.headBase f s = A.headBase f' s := by
  have hη : A.η f s = A.η f' s := (A.searches.searches_congr hv he).1
  unfold headBase
  rw [← hη]
  cases hm : A.η f s with
  | none =>
    have h := A.seed_congr (z := A.center s) (f := f) (f' := f')
      (fun x hx hx' => he x (hv.2.2.1.trans hx) (hx'.trans_le hv.2.2.2))
    rw [h]
  | some m =>
    have h := ((EndSearch.search_some A.searches.B_pos A.searches.S_nonneg).mp hm).1
    have hmb := abs_le.mp (h.2.trans (EndSearch.width_bounds A.searches.B_pos A.searches.S_nonneg).2)
    have hh := A.adjustmentSeed_congr (z := m + A.auxiliary) (f := f) (f' := f')
      (fun x hx hx' => he x (by omega) (by omega))
    simp only [hh]

theorem Parameters.headBase_translate (f : ℤ → α) (s a : ℤ)
    (hnorm : ∀ v s a, A.normalize (shift v a) (s+a) = A.normalize v s+a) :
    A.headBase (shift f a) (s+a) = A.headBase f s + a := by
  unfold headBase
  rw [A.η_translate]
  cases A.η f s with
  | none =>
    have he := finiteSeed_translate A.searches.seed_square f (A.center s) a
    change A.seed (shift f a) (A.center s+a) = (A.seed f (A.center s)).map _ at he
    simp only [Option.map_none,show A.center (s+a)=A.center s+a by unfold center;ring,he]
    cases A.seed f (A.center s) <;> simp [hnorm]
  | some m =>
    have he := finiteSeed_translate (by exact_mod_cast A.adjustMin : (A.searches.d:ℤ)^2 ≤ A.adjustLength)
      f (m+A.auxiliary) a
    change A.adjustmentSeed (shift f a) (m+A.auxiliary+a) = (A.adjustmentSeed f (m+A.auxiliary)).map _ at he
    have hbase : A.scale.markedBase (s+a) (m+a) = A.scale.markedBase s m+a := by
      unfold EpisodeEndpoint.Scale.markedBase
      simp only [add_sub_add_right_eq_sub]
      ring
    simp only [Option.map_some,add_right_comm m a A.auxiliary,he,hbase]
    cases A.adjustmentSeed f (m+A.auxiliary) <;> simp [hnorm]

theorem Parameters.head_shift_local (f : ℤ → α) (s a : ℤ)
    (hlocal : ∀ t, A.localFault (shift f a) (t+a) ↔ A.localFault f t) :
    A.headFault (shift f a) (s+a) ↔ A.headFault f s := by
  have hZ : A.terminalUnstable (shift f a) (s+a) ↔ A.terminalUnstable f s := by
    unfold terminalUnstable
    rw [show A.center (s+a) = A.center s+a by unfold center; ring]
    exact or_congr (StreamShift.unstable a (markers A.searches.rule f a) A.searches.B_pos A.searches.S_nonneg _ _ _)
      (StreamShift.unstable a (markers A.searches.rule f a) A.searches.B_pos A.searches.S_nonneg _ _ _)
  unfold headFault markerRoundingFault
  rw [hZ, add_right_comm s a A.lag, hlocal,A.η_translate,A.ζ_translate]
  cases A.η f s <;> cases A.ζ f s <;> simp

/-- One interval of possible witness markers for the first family. -/
structure Band (α : Type*) where
  d : ℕ
  length : ℕ
  rule : Rule α d length
  left : ℤ
  right : ℤ

namespace Band
open EpisodeCompetition
variable (B : Band α) (H : ℤ)

def Hit (f : ℤ → α) (s : ℤ) :=
  ∃ m ∈ B.rule.markers f, s+B.left ≤ m ∧ m ≤ s+B.right

noncomputable def read (f : ℤ → α) (s : ℤ) (j : Bool) : ℤ :=
  (anchor (B.rule.markers f) B.left B.right H s j).getD s

theorem stable (hH : 0 ≤ H) (hd : 5*H+1 < B.d) (h : B.Hit f s) :
    ∃ j z, ∀ t, |t-s| ≤ H → B.read H f t j = z := by
  obtain ⟨j,z,hj⟩ := stable_anchor (B.rule.separated f) hH hd h
  exact ⟨j,z,fun t ht => by rw [read,hj t ht];rfl⟩

theorem read_translate (f : ℤ → α) (s a : ℤ) (j : Bool) :
    B.read H (shift f a) (s+a) j = B.read H f s j + a := by
  let w := if j then 4*H+1 else H
  have he : anchor (B.rule.markers (shift f a)) B.left B.right H (s+a) j =
      (anchor (B.rule.markers f) B.left B.right H s j).map (·+a) := by
    unfold anchor
    rw [show s+a+B.left-w = s+B.left-w+a by ring,
      show s+a+B.right+H = s+B.right+H+a by ring]
    exact marker_search a (markers B.rule f a) _ _
  rw [read,he,read]
  cases anchor (B.rule.markers f) B.left B.right H s j <;> rfl

def Visible (s l b : ℤ) : Prop :=
  l ≤ s+B.left-(4*H+1)-B.rule.r ∧ s+B.right+H+B.rule.r ≤ b

theorem read_congr (hH : 0 ≤ H) (hv : B.Visible H s l b) (he : AgreesOn f f' l b)
    (j : Bool) : B.read H f s j = B.read H f' s j := by
  have hh : anchor (B.rule.markers f) B.left B.right H s j =
      anchor (B.rule.markers f') B.left B.right H s j := by
    apply MarkerSearch.search_congr
    intro m hm hm'
    apply B.rule.locality
    intro x hx hx'
    obtain ⟨hl,hr⟩ := hv
    apply he x
    · split at hm <;> omega
    · omega
  rw [read,read,hh]

end Band
end StarHeight.EpisodeTerminal
