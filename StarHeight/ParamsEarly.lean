module

public import StarHeight.ParamsTemplates
public import StarHeight.SlotLayout

/-! Allocate the early layout and the preliminary rejection menus together. -/

@[expose] public section

open StarHeight.EpisodeCompetition
open OAI.GeneralizedStarHeight
open scoped Classical

namespace StarHeight.Params

def localFaultBudget (g : ℕ) : ℕ := 2 + 6 * (3 * (g + 1) + 3)

structure EarlyScales {E : Type*} [Fintype E] {K r : ℕ} (C : Compact E K r) (g m : ℕ)
    (j : E → Fin g) where
  width : ℕ
  periodFloor : ℕ
  copies : ℕ
  trials : ℕ
  menu : PhaseOffsets (2^r) copies trials C.h₀
  width_room : C.h₀ ≤ (2:ℤ)^r * width
  floor_eq : menu.initialSpacing = periodFloor
  floor_large : 2 ≤ periodFloor
  menu_room : (∀ t, menu.trial t < (periodFloor : ℤ))
  copies_large : ((C.slots (Compact.translate j width)).card ^ 4 +
    (C.slots (Compact.translate j width)).card ^ 3) * localFaultBudget g < copies
  trials_large : (C.slots (Compact.translate j width)).card * (2^r * copies)^2 < trials
  layout : ∀ N : ℕ, Compact.edges g r width (Fin.last g) + (periodFloor:ℤ)^2 ≤ N →
    0 < N → (∀ p, 0 < p → p < periodFloor → p*m.factorial ∣ N) →
    ∃ L : Record.Layout (E × Priority K r) g periodFloor N m,
      L.index = (fun i => j i.1) ∧
      L.position = C.place (Compact.translate j width) ∧ L.boundary = Compact.edges g r width

namespace EarlyScales

variable {E α : Type*} [Fintype E] [Fintype α] {K r g m : ℕ}
  {C : Compact E K r} {j : E → Fin g}

private theorem cards (a : E × Priority K r → ℤ) (b : E × Priority K r → ℤ) :
    (C.slots a).card = (C.slots b).card := by
  rw [Compact.slots,Compact.slots,Set.toFinset_card,Set.toFinset_card,
    Set.card_range_of_injective (C.place_injective a),Set.card_range_of_injective (C.place_injective b)]

theorem exists_scales : Nonempty (EarlyScales C g m j) := by
  let initial := C.slots (fun _ => 0)
  have hBe : 0 < (2:ℕ)^r := by positivity
  obtain ⟨a,b,d,ha,hb,hd,W,he,_,htrial⟩ :=
    exists_phase_menus (2^r) hBe C.h₀ C.hp.le initial (localFaultBudget g)
  obtain ⟨w,hw,hL⟩ := C.exists_layout j d m
  have hc : (C.slots (Compact.translate j w)).card = initial.card := cards _ _
  exact ⟨⟨w,d,a,b,W,hw,he,hd,htrial,by rwa [hc],by rwa [hc],hL⟩⟩

variable (A : EarlyScales C g m j)

noncomputable def positions := C.slots (Compact.translate j A.width)

def earlyEnd : ℤ := Compact.edges g r A.width (Fin.last g)

theorem earlyEnd_nonneg : 0 ≤ A.earlyEnd := by
  unfold earlyEnd Compact.edges Compact.endpoint
  simp only [Fin.val_last, ite_true]
  positivity

theorem position_room {x : ℤ} (hx : x ∈ A.positions) : 0 < x ∧ 2*x < A.earlyEnd := by
  obtain ⟨i,rfl⟩ := Set.mem_toFinset.mp hx
  exact C.room j A.width_room i

noncomputable def margin : ℤ := 10 * (A.earlyEnd + A.menu.size + C.h₀ + 1)

theorem margin_pos : 0 < A.margin := by
  unfold margin
  have := A.earlyEnd_nonneg
  have := A.menu.size_nonneg
  have := C.hp
  omega

theorem positions_diameter {x y : ℤ} (hx : x ∈ A.positions) (hy : y ∈ A.positions) :
    |x-y| ≤ A.margin := by
  have hX := A.position_room hx
  have hY := A.position_room hy
  have := A.menu.size_nonneg
  have := C.hp
  unfold margin
  exact abs_le.mpr ⟨by omega,by omega⟩

theorem menu_bounds (i : Fin (2^r) × Fin A.copies) :
    0 ≤ A.menu.offset i ∧ A.menu.offset i ≤ A.margin := by
  have := A.earlyEnd_nonneg
  have := A.menu.size_nonneg
  have := C.hp
  have hn := A.menu.le_size i
  have ht : Nonempty (Fin A.trials) := ⟨⟨0, by have := A.trials_large; omega⟩⟩
  obtain ⟨t⟩ := ht
  exact ⟨(A.menu.trial_pos t).le.trans (A.menu.offset_gt_trial i t).le, by unfold margin; omega⟩

noncomputable def outerMod : ℕ := (2^r) * (2*A.margin+1).toNat

theorem outerMod_large : 2*A.margin < (A.outerMod : ℤ) := by
  have h := A.margin_pos
  have hp : (1 : ℤ) ≤ (2:ℤ)^r := one_le_pow₀ (by decide)
  unfold outerMod
  push_cast
  rw [Int.toNat_of_nonneg (by omega)]
  exact (lt_add_one _).trans_le (le_mul_of_one_le_left (by omega) hp)

theorem outerMod_pos : 0 < A.outerMod := by
  have := A.outerMod_large
  have := A.margin_pos
  omega

theorem outerMod_dvd : 2^r ∣ A.outerMod := dvd_mul_right _ _

def firstSeed : ℕ := 3 * A.periodFloor^2 + 1

noncomputable def rejectBound (α : Type*) [Fintype α] : ℕ :=
  (A.earlyEnd+A.menu.size+(A.periodFloor:ℤ)^2+
    2*preliminaryRadius α A.periodFloor A.firstSeed+1).toNat

noncomputable def rejects (v : ℤ → α) (x : ℤ) : Prop :=
  ∃ i, x+A.menu.testOffset i ∈ oneSidedMarkers A.periodFloor A.firstSeed v

theorem rejects_congr {v v' : ℤ → α} {x : ℤ}
    (h : LocalMarkers.AgreesOn v v' x (x+A.rejectBound α)) :
    A.rejects v x ↔ A.rejects v' x := by
  have hr := A.menu.size_nonneg
  have he := A.earlyEnd_nonneg
  have hR : 0 ≤ preliminaryRadius α A.periodFloor A.firstSeed := by
    have hRule : 3*A.periodFloor^2 < A.firstSeed := Nat.lt_succ_self _
    exact (Int.natCast_nonneg _).trans
      (preliminaryRule (α := α) _ _ A.floor_large hRule).radius_ge
  have hd : 0 < A.periodFloor := by have := A.floor_large; omega
  have hK : 0 < A.firstSeed := by unfold firstSeed; positivity
  have hcast : (A.rejectBound α : ℤ) =
      A.earlyEnd+A.menu.size+(A.periodFloor:ℤ)^2+
        2*preliminaryRadius α A.periodFloor A.firstSeed+1 := by
    unfold rejectBound
    exact Int.toNat_of_nonneg (by positivity)
  apply exists_congr
  intro i
  apply oneSidedMarkers_local hd hK
  intro y hy hy'
  have hpos := A.menu.testOffset_pos i
  have hle := A.menu.testOffset_le_size i
  exact h y (by omega) (by have := sq_nonneg (A.periodFloor : ℤ); omega)

theorem rejects_sparse (v : ℤ → α) (s : ℤ) (F : Finset ℤ)
    (h : ∀ x ∈ F, ∀ y ∈ F, |x-y| ≤ C.h₀) :
    (F.filter (fun p => A.rejects v (s+p))).card ≤ 1 := by
  have he : MarkerSearch.Separated (oneSidedMarkers A.periodFloor A.firstSeed v) (A.menu.initialSpacing : ℤ) :=
    A.floor_eq ▸ oneSidedMarkers_separated _ _ _
  have H := A.menu.card_rejected C.hp.le _ he F s h
  refine (le_of_eq ?_).trans H
  congr 1
  ext x
  simp only [Finset.mem_filter]
  rfl

end EarlyScales
end StarHeight.Params
