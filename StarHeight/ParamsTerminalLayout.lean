module

public import StarHeight.ParamsMarkers
public import StarHeight.EpisodeContacts

/-! Terminal search, second seed and endpoint scales. -/

@[expose] public section

open OAI.GeneralizedStarHeight LocalMarkers
open scoped Classical

namespace StarHeight.Params

structure TerminalSizes where
  Be : ℕ
  Be_pos : 0 < Be
  H : ℤ
  H_nonneg : 0 ≤ H
  span : ℤ
  span_nonneg : 0 ≤ span
  previous : ℕ
  monoidCard : ℕ
  outerHead : ℤ
  outerHead_nonneg : 0 ≤ outerHead

namespace TerminalSizes

variable (C : TerminalSizes)

def slope : ℤ := 4 * (C.H + C.span + 1) + 1

def spacing : ℕ :=
  (10 * ((C.Be : ℤ) * C.slope + C.H + C.span + C.previous + 1) + 1).toNat

def seedLength : ℕ := 3 * C.spacing ^ 2 + 1

def adjustLength : ℕ := C.spacing ^ 2 + C.monoidCard * C.spacing

def searchWidth : ℤ := 3 * C.spacing + ((C.Be : ℤ) - 1) * C.slope

theorem slope_pos : 0 < C.slope := by
  unfold slope
  linarith [C.H_nonneg, C.span_nonneg]

theorem spacing_eq : (C.spacing : ℤ) =
    10 * ((C.Be : ℤ) * C.slope + C.H + C.span + C.previous + 1) + 1 := by
  have := C.slope_pos
  have := C.H_nonneg
  have := C.span_nonneg
  unfold spacing
  exact Int.toNat_of_nonneg (by positivity)

theorem spacing_ge : 2 ≤ C.spacing := by
  have he := C.spacing_eq
  have hprod : 0 ≤ (C.Be : ℤ) * C.slope := mul_nonneg (by positivity) C.slope_pos.le
  have := C.H_nonneg
  have := C.span_nonneg
  omega

theorem width_nonneg : 0 ≤ C.searchWidth := by
  have hBe : (1 : ℤ) ≤ C.Be := by exact_mod_cast Nat.succ_le_of_lt C.Be_pos
  unfold searchWidth
  exact add_nonneg (by positivity) (mul_nonneg (by omega) C.slope_pos.le)

variable (α : Type*) [Fintype α]

noncomputable def rule : LocalMarkers.Rule α C.spacing C.seedLength :=
  preliminaryRule _ _ C.spacing_ge (Nat.lt_succ_self _)

noncomputable def offset : ℤ :=
  C.outerHead + 2 * C.span + 10 * C.H + C.searchWidth + (C.rule α).r + 1

/-- The second seed starts after all original seeds even for displaced starts. -/
def auxiliary : ℤ := C.searchWidth + C.seedLength + 2 * C.span + 1

noncomputable def head : ℤ :=
  C.offset α + C.searchWidth + (C.rule α).r + C.auxiliary + C.adjustLength + C.seedLength +
    C.span + 10 * C.H + 1

noncomputable def searches : CanonicalEpisodes.Parameters α where
  B := C.Be
  S := C.slope
  d := C.spacing
  K := C.seedLength
  offset := C.offset α
  tail := 1
  rule := C.rule α
  B_pos := by exact_mod_cast C.Be_pos
  S_nonneg := C.slope_pos.le
  d_ge := C.spacing_ge
  seed_long := Nat.lt_succ_self _
  tail_pos := by norm_num

theorem terminal_before_head {l s z b : ℤ} (hl : l ≤ s + C.outerHead + C.span)
    (hz : z = s + C.offset α) (hb : s + C.head α ≤ b) :
    (C.searches α).Visible l b z := by
  subst z
  have hrad : 0 ≤ (C.rule α).r := (Int.natCast_nonneg _).trans (C.rule α).radius_ge
  have hs := C.width_nonneg
  have hW := C.span_nonneg
  have hH := C.H_nonneg
  have hseed : 0 ≤ (C.seedLength : ℤ) := by positivity
  have hAdj : 0 ≤ (C.adjustLength : ℤ) := by positivity
  have hAux : 0 ≤ C.auxiliary := by unfold auxiliary; omega
  change l ≤ s + C.offset α - C.searchWidth - (C.rule α).r ∧
    s + C.offset α + C.searchWidth + (C.rule α).r ≤ b ∧
    l ≤ s + C.offset α ∧ s + C.offset α + C.seedLength ≤ b
  unfold head at hb
  unfold offset at hb ⊢
  omega

/-- A terminal parameter set before adding the early contact rule. -/
noncomputable def withoutContacts {V : Type*} [AddCommGroup V]
    (A : Normalization α C.spacing) (_hmod : A.endpointMod = C.Be)
    (lag ell N : ℤ) (clock : ℤ →+ V) (W : Set V)
    (fault : (ℤ → α) → ℤ → Prop) (adjust : (ℤ → α) → (ℤ → α) → ℤ) :
    EpisodeTerminal.Parameters α V where
  searches := C.searches α
  scale := ⟨C.Be, ell, C.Be * ell, N⟩
  lag := lag
  span := C.span
  normalizationBound := A.bound
  auxiliary := C.auxiliary
  adjustLength := C.adjustLength
  adjustMin := Nat.le_add_right _ _
  clock := clock
  badClock := W
  localFault := fault
  normalize := A.normalize
  adjustment := adjust
  contactBase := fun _ _ => none
  same_modulus := rfl

theorem withoutContacts_bounds {V : Type*} [AddCommGroup V]
    (A : Normalization α C.spacing) (hmod : A.endpointMod = C.Be)
    (lag ell N : ℤ) (clock : ℤ →+ V) (W : Set V)
    (fault : (ℤ → α) → ℤ → Prop) (adjust : (ℤ → α) → (ℤ → α) → ℤ)
    (hell : 0 < ell) (hBound : A.bound ≤ (C.Be : ℤ) * ell) :
    (C.withoutContacts α A hmod lag ell N clock W fault adjust).Bounds := by
  refine ⟨hell, rfl, A.normalize_bounds, ?_, hBound, ?_⟩
  · change 0 ≤ A.bound
    unfold Normalization.bound
    exact add_nonneg A.lead_nonneg (by positivity)
  · simp [withoutContacts]

theorem withoutContacts_norm_dvd {V : Type*} [AddCommGroup V]
    (A : Normalization α C.spacing) (hmod : A.endpointMod = C.Be)
    (lag ell N : ℤ) (clock : ℤ →+ V) (W : Set V)
    (fault : (ℤ → α) → ℤ → Prop) (adjust : (ℤ → α) → (ℤ → α) → ℤ)
    (v : ℤ → α) (s : ℤ) :
    (C.Be : ℤ) ∣ (C.withoutContacts α A hmod lag ell N clock W fault adjust).normalize v s - s := by
  change (C.Be : ℤ) ∣ A.normalize v s - s
  rw [← hmod]
  exact A.normalize_dvd v s

end TerminalSizes

end StarHeight.Params
