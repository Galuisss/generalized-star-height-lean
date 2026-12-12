module

public import StarHeight.DeepCross

@[expose] public section

namespace StarHeight.DeepPads

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers
open scoped Computability
open DeepCross

variable {α : Type*}

/-- The length-`N` blocks read at legal phases of short periodic templates. -/
def padding (d N : ℕ) (legal : (ℤ → α) → ℤ → Prop) : Language α :=
  {w | ∃ v : ℤ → α, ShortPeriod d v ∧ legal v 0 ∧ w = segment v 0 N}

theorem size {d N : ℕ} {legal : (ℤ → α) → ℤ → Prop} {w : List α}
    (hw : w ∈ padding d N legal) : w.length = N := by
  obtain ⟨v, _, _, rfl⟩ := hw
  exact length_segment _ _ _

theorem finite [Finite α] (d N : ℕ) (legal : (ℤ → α) → ℤ → Prop) :
    (padding d N legal : Set (List α)).Finite :=
  (List.finite_length_eq α N).subset fun _ h => size h

private theorem shifted_period {d : ℕ} {v : ℤ → α} (h : ShortPeriod d v) (s : ℤ) :
    ShortPeriod d (fun i => v (i + s)) := by
  obtain ⟨p, hp, hpd, hper⟩ := h
  exact ⟨p, hp, hpd, hper.add_const s⟩

/-- A physical occurrence of a padding block gives a legal continuation
on its whole interval, with the original coordinates restored. -/
theorem mem_padding_piece {d N : ℕ} {legal : (ℤ → α) → ℤ → Prop}
    (hCov : ∀ v s, legal v s ↔ legal (fun i => v (i + s)) 0)
    {f : ℤ → α} {a b : ℤ} (hLen : b - a = N) :
    piece f a b ∈ padding d N legal ↔
      ∃ v : ℤ → α, ShortPeriod d v ∧ legal v a ∧ AgreesOn f v a b := by
  constructor
  · rintro ⟨u, hp, hLegal, hword⟩
    let v (i : ℤ) := u (i + -a)
    have hV : (fun i => v (i + a)) = u := by
      funext i
      dsimp [v]
      rw [show i + a + -a = i by omega]
    refine ⟨v, shifted_period hp (-a), (hCov _ _).mpr (hV.symm ▸ hLegal), ?_⟩
    intro i hi hi'
    rw [piece, hLen, Int.toNat_natCast] at hword
    have hval := congrFun (List.ofFn_inj.mp hword) (⟨(i - a).toNat, by omega⟩ : Fin N)
    change f (a + ((i - a).toNat : ℤ)) = u (0 + ((i - a).toNat : ℤ)) at hval
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ i - a), Int.zero_add,
      show a + (i - a) = i by omega] at hval
    exact hval
  · rintro ⟨v, hp, hLegal, hAg⟩
    refine ⟨fun i => v (i + a), shifted_period hp a, (hCov _ _).mp hLegal, ?_⟩
    have hab : a ≤ b := by omega
    rw [piece_congr hab hAg, segment_translate, Int.zero_add, piece, hLen, Int.toNat_natCast]

/-- Agreement on each block implies agreement from the initial cut to the
end of the padding, so all lookback tests use one continuation. -/
theorem agrees_on_blocks {f v : ℤ → α} {k N : ℤ} (n : ℕ)
    (H : ∀ j : ℕ, j < n → AgreesOn f v (k + (j : ℤ) * N) (k + ((j + 1 : ℕ) : ℤ) * N)) :
    AgreesOn f v k (k + (n : ℤ) * N) := by
  induction n with
  | zero => intro i hi hi'; simp at hi'; omega
  | succ n ih =>
    intro i hi hi'
    by_cases h : i < k + (n : ℤ) * N
    · exact ih (fun j hj => H j (by omega)) i hi h
    · exact H n (by omega) i (le_of_not_gt h) hi'

end StarHeight.DeepPads
