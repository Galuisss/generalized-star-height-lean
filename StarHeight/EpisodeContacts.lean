module

public import StarHeight.EpisodeTerminal
public import StarHeight.EpisodeCompetition

@[expose] public section

namespace StarHeight
namespace EpisodeTerminal

open EpisodeCompetition EpisodeEndpoint OAI.GeneralizedStarHeight
open scoped Classical

variable {α V : Type*} [AddCommGroup V] (A : Parameters α V)

noncomputable def selectedContact (P : Finset ℤ) (C : Contest) (s : ℤ) :
    Option (ℤ × ℤ) :=
  if C.eligible s then none else
  if h : ∃ kh : ℤ × ℤ, kh.1 - s ∈ P ∧ C.Selected P kh.1 kh.2 then some h.choose else none

theorem selectedContact_some {P : Finset ℤ} {C : Contest} {s k h : ℤ}
    (he : selectedContact P C s = some (k,h)) :
    k - s ∈ P ∧ C.Selected P k h := by
  unfold selectedContact at he
  split at he
  · contradiction
  split_ifs at he with hsel
  have hs := hsel.choose_spec
  rw [Option.some.inj he] at hs
  exact hs

theorem selectedContact_of_selected {P : Finset ℤ} {C : Contest} (hP : FourSumUnique P)
    {s k h : ℤ} (hs : ¬ C.eligible s) (hpos : k-s ∈ P) (hsel : C.Selected P k h) :
    selectedContact P C s = some (k,h) := by
  have he : ∃ kh : ℤ × ℤ, kh.1 - s ∈ P ∧ C.Selected P kh.1 kh.2 := ⟨(k,h),hpos,hsel⟩
  rw [selectedContact, ite_eq_right hs, dite_eq_left he]
  apply congrArg some
  exact Prod.ext
    (C.selected_unique_at_ineligible hP hs he.choose_spec.1 hpos he.choose_spec.2 hsel).1
    (C.selected_unique_at_ineligible hP hs he.choose_spec.1 hpos he.choose_spec.2 hsel).2

/-- The base of a head can be determined without looking for any disagreement. -/
noncomputable def Parameters.headBase (f : ℤ → α) (s : ℤ) : ℤ :=
  match A.η f s with
  | some m =>
    let v₀ := A.scale.markedBase s m
    (A.adjustmentSeed f (m + A.auxiliary)).elim v₀ (fun v => A.normalize v v₀)
  | none => (A.seed f (A.center s)).elim s (fun v => A.normalize v s)

theorem Parameters.headBase_bounds (H : A.Bounds) (f : ℤ → α) (s : ℤ) :
    s - 3*A.scale.width - A.normalizationBound ≤ A.headBase f s ∧ A.headBase f s ≤ s := by
  have hU := H.bound_nonneg
  have hW := H.width_pos A
  unfold Parameters.headBase
  cases heta : A.η f s with
  | some m =>
    let v₀ := A.scale.markedBase s m
    have h₀ : 0 ≤ A.scale.roundState (m-s) := Int.emod_nonneg _ hW.ne'
    have h₁ : A.scale.roundState (m-s) < A.scale.width := Int.emod_lt_of_pos _ hW
    have hv : s - 3*A.scale.width ≤ v₀ ∧ v₀ ≤ s := by
      dsimp only [v₀, EpisodeEndpoint.Scale.markedBase]
      omega
    change _ ≤ (A.adjustmentSeed f (m+A.auxiliary)).elim v₀ (fun v => A.normalize v v₀) ∧
      (A.adjustmentSeed f (m+A.auxiliary)).elim v₀ (fun v => A.normalize v v₀) ≤ s
    cases he : A.adjustmentSeed f (m+A.auxiliary) with
    | none => simp; omega
    | some v =>
      have h := H.normalization v v₀
      simp only [Option.elim_some]
      change _ ≤ A.normalize v v₀ ∧ A.normalize v v₀ ≤ _
      omega
  | none =>
    cases he : A.seed f (A.center s) with
    | none => simp; omega
    | some v =>
      have h := H.normalization v s
      simp; omega

/-- The contact is selected entirely by the first family's head predicates. -/
noncomputable def Parameters.withContacts (P : Finset ℤ) (contest : (ℤ → α) → Contest) :
    Parameters α V :=
  { A with contactBase := fun f s =>
      (selectedContact P (contest f) s).map (fun kh => A.headBase f kh.2) }

theorem Parameters.withContacts_bounds (H : A.Bounds) (P : Finset ℤ)
    (contest : (ℤ → α) → Contest)
    (hP : ∀ p ∈ P, ∀ q ∈ P, |p-q| ≤ A.scale.width) :
    (A.withContacts P contest).Bounds := by
  refine ⟨H.stride_pos, H.width, H.normalization, H.bound_nonneg, H.bound_le_width, ?_⟩
  intro f s b he
  obtain ⟨⟨k,h⟩, hh₁, hh₂⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨hp, hsel⟩ := selectedContact_some hh₁
  have hclose := hP (k-s) hp (k-h) hsel.passes.offset
  rw [show (k-s)-(k-h) = h-s by ring] at hclose
  have hv := A.headBase_bounds H f h
  have hd := H.bound_le_width
  have ⟨hlo,hhi⟩ := abs_le.mp hclose
  change A.headBase f h = b at hh₂
  change s - 5*A.scale.width ≤ b ∧ b ≤ s + A.scale.width
  constructor <;> omega

end EpisodeTerminal
end StarHeight
