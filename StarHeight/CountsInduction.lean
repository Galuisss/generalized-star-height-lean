module

public import StarHeight.CountsBase

/-! The length induction for counts on represented prefix codes. -/

@[expose] public section

open scoped Computability BigOperators
open List

namespace StarHeight

universe u
variable {A α : Type u}

def OrdinaryCountsBelow [DecidableEq A] (n m : ℕ) (L : A → Language α) : Prop :=
  ∀ v : List A, v.length < n →
    FibersAtMost 1 L (fun w => (subsequenceCount v w : ZMod m))

def IndexedCountsBelow [DecidableEq A] (n m d : ℕ) (hd : 0 < d) (L : A → Language α) : Prop :=
  ∀ v : List (A × Fin d), v.length < n →
    FibersAtMost 1 L (fun w => (subsequenceCount v (readPhase hd w) : ZMod m))

def packetLanguage (L : A → Language α) (a : A) (m : ℕ) (p : Packet a m) : Language α :=
  wordLanguage L (packetLabels a m p)

theorem packetLanguage_isLabelCode {L : A → Language α} (hL : IsLabelCode L)
    (a : A) {m : ℕ} (hm : 0 < m) : IsLabelCode (packetLanguage L a m) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    exact packetLabels_nonempty a hm p (hL.wordLanguage_empty hp)
  · intro p q x y hx hy hxy
    obtain ⟨hpre, he⟩ := hL.wordLanguage_prefix hx hy hxy
    have e := packetLabels_prefix_eq a m hpre
    exact ⟨e, he (congrArg (packetLabels a m) e)⟩

end StarHeight
