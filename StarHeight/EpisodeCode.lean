module

public import StarHeight.Basic
public import OAI.Computability.StarHeight.PeriodicSplicing

@[expose] public section

namespace StarHeight

open OAI.GeneralizedStarHeight EpisodeAlgebra
open scoped Computability

/-- A bounded head test selects the episode class and a length at least the head length. -/
structure EpisodeDecision (α : Type*) where
  head : ℕ
  maxLength : ℕ
  head_pos : 0 < head
  kind : List α → Bool
  length : List α → ℕ
  bounds : ∀ w, w.length = head → head ≤ length w ∧ length w ≤ maxLength

namespace EpisodeDecision

variable {α : Type*} (D : EpisodeDecision α)

def episodes : Language α :=
  {w | D.head ≤ w.length ∧ w.length = D.length (w.take D.head)}

def regular : Language α :=
  {w | w ∈ D.episodes ∧ D.kind (w.take D.head) = true}

def restart : Language α :=
  {w | w ∈ D.episodes ∧ D.kind (w.take D.head) = false}

theorem kinds : D.episodes = D.regular ⊔ D.restart := by
  ext w
  constructor
  · intro hw
    cases h : D.kind (w.take D.head)
    · exact Or.inr ⟨hw, h⟩
    · exact Or.inl ⟨hw, h⟩
  · rintro (h | h)
    · exact h.1
    · exact h.1

theorem kinds_disjoint : Disjoint D.regular D.restart := by
  exact Set.disjoint_left.mpr fun _ hr hc => by
    have h := hr.2.symm.trans hc.2
    cases h

theorem code : IsPrefixCode D.episodes := by
  constructor
  · intro h
    have h₀ : D.head ≤ 0 := h.1
    have hD := D.head_pos
    omega
  · intro u v hu hv hup
    obtain ⟨hu₁, hu₂⟩ := hu
    obtain ⟨_, hv₂⟩ := hv
    have heq : u.take D.head = v.take D.head := by
      have h := congrArg (List.take D.head) (List.prefix_iff_eq_take.mp hup)
      simpa [List.take_take, Nat.min_eq_left hu₁] using h
    have hend : u.length = v.length := by rw [hu₂, hv₂, heq]
    exact hup.eq_of_length hend

theorem length_bound {w : List α} (hw : w ∈ D.episodes) : w.length ≤ D.maxLength := by
  obtain ⟨h₀, h₁⟩ := hw
  have h : (w.take D.head).length = D.head := by simp [List.length_take, Nat.min_eq_left h₀]
  exact h₁.trans_le (D.bounds _ h).2

theorem episode_finite [Finite α] : Set.Finite (D.episodes : Set (List α)) :=
  (List.finite_length_le α D.maxLength).subset fun _ hw => D.length_bound hw

theorem complete {w : List α} (hw : D.maxLength ≤ w.length) (hh : D.head ≤ w.length) :
    ∃ e ∈ D.episodes, e <+: w := by
  let h := w.take D.head
  have hlen : h.length = D.head := by simp [h, List.length_take, Nat.min_eq_left hh]
  obtain ⟨hle, hge⟩ := D.bounds h hlen
  let e := w.take (D.length h)
  have helen : e.length = D.length h := by simp [e, List.length_take, Nat.min_eq_left (hge.trans hw)]
  have heh : e.take D.head = h := by simp [e, h, List.take_take, Nat.min_eq_left hle]
  refine ⟨e, ⟨?_, ?_⟩, List.take_prefix _ _⟩
  · exact helen ▸ hle
  · rw [heh]
    exact helen

theorem remainder_finite [Finite α] : Set.Finite (remainder D.episodes : Set (List α)) := by
  apply (List.finite_length_le α (max D.head D.maxLength)).subset
  intro w hw
  change w.length ≤ max D.head D.maxLength
  by_contra! h
  obtain ⟨e, he, hp⟩ := D.complete ((le_max_right _ _).trans h.le) ((le_max_left _ _).trans h.le)
  exact hw e he hp

end EpisodeDecision
end StarHeight
