module

public import StarHeight.Shift
public import OAI.Computability.StarHeight.Actions
public import OAI.Computability.StarHeight.Markers

@[expose] public section

namespace StarHeight
namespace EpisodeOuter

open OAI.GeneralizedStarHeight RightRegular

variable {M : Type*} [Monoid M] [Fintype M]

abbrev Entry (M : Type*) := M × M × M × M

def actualProduct {g : ℕ} (d : Fin g → Entry M) : M :=
  (List.ofFn fun i => (d i).1).prod

/-- The outer table retains the unshifted action whenever every prediction is correct. -/
theorem exists_outer_table :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ β : (Fin (n + 3) → Entry M) → V M,
        (∀ d, β (predictedCell d d) = 0) ∧
        ∀ (a : Fin (n + 3) → Entry M) (x : V M), ∃ i : Fin (n + 3), ∀ m : Entry M,
          action M (actualProduct (Function.update a i m)) x + β (Function.update a i m) =
            action M (actualProduct a) x + β a := by
  classical
  obtain ⟨n₀, _, hn₀⟩ := exists_shiftTable (Entry M) (V M) (V M)
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨β, hβ₀, hβ₁⟩ := hn₀ (n + 3) (by omega)
    (fun a x => action M (actualProduct a) x)
    (Set.range (fun d : Fin (n + 3) → M => predictedCell d d))
    (fun _ => 0) (predicted_cells_pairwise (by omega))
  exact ⟨β, fun d => hβ₀ ⟨d, rfl⟩, hβ₁⟩

structure SearchProducts (M : Type*) (g : ℕ) where
  head : M
  entries : Fin g → Entry M
  tail : M

structure Snapshot (M : Type*) [Monoid M] (g : ℕ) where
  before : M
  forwardPatch : M
  backwardPatch : M
  middle : M
  after : M
  search : Option (SearchProducts M g)
  patch : forwardPatch * backwardPatch * middle = middle
  factor : ∀ F, search = some F → backwardPatch * middle =
    F.head * actualProduct F.entries * F.tail

variable {g : ℕ}

noncomputable def inputField (D : Snapshot M g) (x : V M) : V M :=
  action M (D.before * D.forwardPatch) x

noncomputable def shiftedMiddle (D : Snapshot M g) (X : V M) : V M :=
  action M (D.backwardPatch * D.middle) X

noncomputable def baseCorrection (D : Snapshot M g) (β : (Fin g → Entry M) → V M)
    (unequal : Option (V M × V M)) : V M :=
  match unequal with
  | some (X, Y) => Y - shiftedMiddle D X
  | none => match D.search with
    | none => 0
    | some F => action M F.tail (β F.entries)

noncomputable def update (D : Snapshot M g) (β : (Fin g → Entry M) → V M)
    (unequal : Option (V M × V M)) (x : V M) : V M :=
  action M (D.before * D.middle * D.after) x +
    action M D.after (baseCorrection D β unequal)

theorem patched_input (D : Snapshot M g) (x : V M) :
    shiftedMiddle D (inputField D x) = action M (D.before * D.middle) x := by
  unfold shiftedMiddle inputField
  rw [← LinearMap.comp_apply, ← action_mul]
  have he : D.before * D.forwardPatch * (D.backwardPatch * D.middle) = D.before * D.middle := by
    rw [mul_assoc, ← mul_assoc D.forwardPatch, D.patch]
  rw [he]

theorem final_update (D : Snapshot M g) (β : (Fin g → Entry M) → V M)
    (unequal : Option (V M × V M)) (x : V M) :
    update D β unequal x = action M D.after
      (shiftedMiddle D (inputField D x) + baseCorrection D β unequal) := by
  rw [update, action_mul, LinearMap.comp_apply, map_add, patched_input]

/-- A successful unequal edge transmits its prescribed output through the final product. -/
theorem transmit_unequal (D : Snapshot M g) (β : (Fin g → Entry M) → V M)
    (x X Y : V M) (hX : X = inputField D x) :
    update D β (some (X, Y)) x = action M D.after Y := by
  rw [final_update, ← hX]
  congr 1
  simp only [baseCorrection]
  abel

/-- An equal-tag periodic certificate checks only the two visible parts of the product. -/
theorem transmit_periodic (D : Snapshot M g) (β : (Fin g → Entry M) → V M)
    {x X Y : V M} {leftProduct rightProduct : M} (hf : D.search = none)
    (hX : X = inputField D x) (hmul : leftProduct * rightProduct = D.backwardPatch * D.middle)
    (hY : Y = action M rightProduct (action M leftProduct X)) :
    update D β none x = action M D.after Y := by
  have hY' : Y = shiftedMiddle D X := by
    rw [shiftedMiddle, ← hmul, action_mul, LinearMap.comp_apply]
    exact hY
  rw [final_update, ← hX, hY']
  simp [baseCorrection, hf]

/-- An equal-tag main certificate can leave one of the encoded coordinates unread. -/
theorem transmit_main (D : Snapshot M g) (β : (Fin g → Entry M) → V M)
    {x X Y Y₀ : V M} {F : SearchProducts M g} {a : Fin g → Entry M} (j : Fin g)
    (hf : D.search = some F) (hX : X = inputField D x)
    (hmatch : ∀ i, i ≠ j → a i = F.entries i)
    (hcert : ∀ m : Entry M,
      action M (actualProduct (Function.update a j m)) (action M F.head X) +
        β (Function.update a j m) = Y₀)
    (hY : Y = action M F.tail Y₀) :
    update D β none x = action M D.after Y := by
  classical
  have htuple : Function.update a j (F.entries j) = F.entries := by
    funext i
    by_cases h : i = j
    · subst i
      simp
    · simpa [Function.update_of_ne h] using hmatch i h
  have h := hcert (F.entries j)
  rw [htuple] at h
  rw [final_update, ← hX, baseCorrection, hf, shiftedMiddle, D.factor F hf,
    action_mul, LinearMap.comp_apply, action_mul, LinearMap.comp_apply, hY, ← map_add, h]

theorem periodic_diagonal_correction [NeZero g] (D : Snapshot M g) (β : (Fin g → Entry M) → V M)
    (hβ : ∀ d, β (predictedCell d d) = 0) {F : SearchProducts M g}
    (hF : D.search = some F) (hprediction : ∃ d, F.entries = predictedCell d d) :
    baseCorrection D β none = 0 := by
  obtain ⟨d, hd⟩ := hprediction
  simp [baseCorrection, hF, hd, hβ]

theorem absorption_of_full_turns (c tail : M) (q : ℕ) :
    c ^ (q * (Fintype.card M).factorial) * (c ^ Fintype.card M * tail) =
      c ^ Fintype.card M * tail := by
  rw [← mul_assoc, ← pow_add, Nat.add_comm]
  rw [FiniteMonoidPeriod.pow_factorial c (le_refl _) q]

end EpisodeOuter
end StarHeight
