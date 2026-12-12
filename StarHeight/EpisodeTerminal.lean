module

public import StarHeight.EpisodeCode
public import StarHeight.EpisodeEndpoint
public import StarHeight.EpisodeDeep
public import StarHeight.EpisodeLocal
public import OAI.Computability.StarHeight.ExceptionalOrigins
public import OAI.Computability.StarHeight.CanonicalEpisodes

@[expose] public section

namespace StarHeight
namespace EpisodeTerminal

open OAI.GeneralizedStarHeight LocalMarkers
open scoped Classical

variable {α V : Type*} [AddCommGroup V]

structure Parameters (α V : Type*) [AddCommGroup V] where
  searches : CanonicalEpisodes.Parameters α
  scale : EpisodeEndpoint.Scale
  lag : ℤ
  span : ℤ
  normalizationBound : ℤ
  auxiliary : ℤ
  adjustLength : ℕ
  adjustMin : searches.d ^ 2 ≤ adjustLength
  clock : ℤ →+ V
  badClock : Set V
  localFault : (ℤ → α) → ℤ → Prop
  normalize : (ℤ → α) → ℤ → ℤ
  adjustment : (ℤ → α) → (ℤ → α) → ℤ
  contactBase : (ℤ → α) → ℤ → Option ℤ
  same_modulus : searches.B = scale.modulus

namespace Parameters

variable (A : Parameters α V)

def center (s : ℤ) : ℤ :=
  s + A.lag + A.searches.offset

noncomputable def η (f : ℤ → α) (s : ℤ) : Option ℤ :=
  A.searches.small f (A.center s)

noncomputable def ζ (f : ℤ → α) (s : ℤ) : Option ℤ :=
  A.searches.large f (A.center s)

noncomputable def finiteSeed (d K : ℕ) (f : ℤ → α) (z : ℤ) : Option (ℤ → α) :=
  if h : ∃ v, ShortContinuation d K f z v then some h.choose else none

theorem finiteSeed_spec {d K : ℕ} (hK : (d : ℤ) ^ 2 ≤ K) {f : ℤ → α} {z : ℤ} {v : ℤ → α} :
    finiteSeed d K f z = some v ↔ ShortContinuation d K f z v := by
  unfold finiteSeed
  split_ifs with h
  · constructor
    · intro hv
      simpa [Option.some.inj hv] using h.choose_spec
    · intro hv
      congr 1
      exact short_continuations_equal h.choose_spec hv (by simpa using hK)
  · exact ⟨by simp, fun hv => (h ⟨v, hv⟩).elim⟩

theorem finiteSeed_congr {d K : ℕ} (hK : (d : ℤ) ^ 2 ≤ K) {f f' : ℤ → α} {z : ℤ}
    (h : AgreesOn f f' z (z + K)) : finiteSeed d K f z = finiteSeed d K f' z := by
  cases hv : finiteSeed d K f z with
  | none =>
    cases hv' : finiteSeed d K f' z with
    | none => rfl
    | some v =>
      have hh := (EpisodeEnd.shortCont_congr h).mpr ((finiteSeed_spec hK).mp hv')
      rw [(finiteSeed_spec hK).mpr hh] at hv
      cases hv
  | some v =>
    exact ((finiteSeed_spec hK).mpr ((EpisodeEnd.shortCont_congr h).mp ((finiteSeed_spec hK).mp hv))).symm

noncomputable def seed (f : ℤ → α) (z : ℤ) : Option (ℤ → α) :=
  finiteSeed A.searches.d A.searches.K f z

noncomputable def adjustmentSeed (f : ℤ → α) (z : ℤ) : Option (ℤ → α) :=
  finiteSeed A.searches.d A.adjustLength f z

theorem seed_spec {f : ℤ → α} {z : ℤ} {v : ℤ → α} :
    A.seed f z = some v ↔ ShortContinuation A.searches.d A.searches.K f z v :=
  finiteSeed_spec A.searches.seed_square

theorem adjustmentSeed_spec {f : ℤ → α} {z : ℤ} {v : ℤ → α} :
    A.adjustmentSeed f z = some v ↔ ShortContinuation A.searches.d A.adjustLength f z v :=
  finiteSeed_spec (by exact_mod_cast A.adjustMin)

theorem seed_congr {f f' : ℤ → α} {z : ℤ}
    (h : AgreesOn f f' z (z + A.searches.K)) : A.seed f z = A.seed f' z :=
  finiteSeed_congr A.searches.seed_square h

theorem adjustmentSeed_congr {f f' : ℤ → α} {z : ℤ}
    (h : AgreesOn f f' z (z + A.adjustLength)) : A.adjustmentSeed f z = A.adjustmentSeed f' z :=
  finiteSeed_congr (by exact_mod_cast A.adjustMin) h

theorem seed_of_no_marker {f : ℤ → α} {s : ℤ} (hη : A.η f s = none) :
    ∃ v, A.seed f (A.center s) = some v := by
  have hn : ∀ x, A.center s - A.searches.d ≤ x → x ≤ A.center s + A.searches.d →
      x ∉ A.searches.rule.markers f := by
    intro x hx hx' hm
    apply (EndSearch.search_none A.searches.B_pos A.searches.S_nonneg).mp hη x
    refine ⟨hm, (abs_le.mpr ⟨by omega, by omega⟩).trans
      (EndSearch.width_bounds A.searches.B_pos A.searches.S_nonneg).1⟩
  have h1 : A.searches.d ≤ A.searches.K := by
    have hd := A.searches.d_ge
    have hK := A.searches.seed_long
    nlinarith
  obtain ⟨v, hv⟩ := short_continuation_exists h1 f _ (A.searches.rule.periodic f _ hn)
  exact ⟨v, (A.seed_spec).mpr hv⟩

theorem overlap_seeds {f : ℤ → α} {z z' : ℤ} {v v' : ℤ → α}
    (hv : A.seed f z = some v) (hv' : A.seed f z' = some v')
    (hover : (A.searches.d : ℤ) ^ 2 ≤ A.searches.K - |z - z'|) :
    v = v' := short_continuations_equal ((A.seed_spec).mp hv) ((A.seed_spec).mp hv') hover

noncomputable def mismatch (f v : ℤ → α) (z limit : ℤ) : Option ℤ :=
  MarkerSearch.search {x | f x ≠ v x} z (limit - 1)

theorem mismatch_congr {f f' v : ℤ → α} {z limit : ℤ}
    (he : AgreesOn f f' z limit) : mismatch f v z limit = mismatch f' v z limit := by
  apply MarkerSearch.search_congr
  intro m hm hm'
  simp only [Set.mem_ofPred_eq, he m hm (by omega)]

noncomputable def nextMismatch (A : Parameters α V) (f : ℤ → α) (v : ℤ → α)
    (seedPosition base : ℤ) : Option ℤ :=
  mismatch f v seedPosition (base + A.scale.stop)

def markerRoundingFault (f : ℤ → α) (s : ℤ) : Prop :=
  ∃ m, A.η f s = some m ∧
    EpisodeDeep.CloseMod A.scale.width A.span (m - s - ((m - s) % A.scale.modulus) * A.scale.stride)

def terminalUnstable (f : ℤ → α) (s : ℤ) : Prop :=
  EndSearch.Unstable (A.searches.rule.markers f) A.searches.B A.searches.S A.searches.d (A.center s) A.span ∨
  EndSearch.Unstable (A.searches.rule.markers f) A.searches.B A.searches.S (3 * A.searches.d) (A.center s) A.span

def headFault (f : ℤ → α) (s : ℤ) : Prop :=
  A.terminalUnstable f s ∨ A.localFault f (s + A.lag) ∨ A.markerRoundingFault f s ∨
    ∃ m, A.ζ f s = some m ∧ A.clock (m - (s + A.lag)) ∈ A.badClock

structure Result (α : Type*) where
  regular : Bool
  reference : Option ℤ
  seed : Option (ℤ → α)
  base : ℤ
  disagreement : Option ℤ
  anchor : ℤ
  ending : ℤ
  endFault : Prop

noncomputable def adjustedAnchor (f v : ℤ → α) (q : ℤ) : ℤ :=
  match A.adjustmentSeed f q with
  | some v' => q + A.adjustment v v'
  | none => q

noncomputable def marked (f : ℤ → α) (s m : ℤ) : Result α :=
  let w := A.adjustmentSeed f (m + A.auxiliary)
  let base₀ := A.scale.markedBase s m
  let base := (w.map (fun v => A.normalize v base₀)).getD base₀
  let q := w.bind (fun v => A.nextMismatch f v (m + A.auxiliary) base)
  ⟨true, some m, w, base, q, (A.ζ f s).getD m, A.scale.markedEnd base q, False⟩

noncomputable def restart (f : ℤ → α) (s : ℤ) (v : ℤ → α) (sstar : ℤ) : Result α :=
  let base := if A.headFault f s then sstar else (A.contactBase f s).getD sstar
  let q := A.nextMismatch f v (A.center s) base
  ⟨false, none, some v, base, q, s, A.scale.restartEnd base q, False⟩

noncomputable def unmarked (f : ℤ → α) (s : ℤ) (v : ℤ → α) : Result α :=
  let base := A.normalize v s
  let q := A.nextMismatch f v (A.center s) base
  match q with
  | none => A.restart f s v base
  | some q =>
    match A.scale.unmarkedEnd base q with
    | none => A.restart f s v base
    | some e => ⟨true, none, some v, base, some q, (A.ζ f s).getD (A.adjustedAnchor f v q), e,
        A.scale.ordinaryFault A.span A.normalizationBound (decide (base = s)) (q - base)⟩

/-- The terminal tests evaluate only the two marker returns and bounded disagreements. -/
noncomputable def evaluate (f : ℤ → α) (s : ℤ) : Result α :=
  match A.η f s with
  | some m => A.marked f s m
  | none => match A.seed f (A.center s) with
    | some v => A.unmarked f s v
    | none => ⟨false, none, none, s, none, s, s + A.scale.restartLength, False⟩

theorem evaluate_marked {f : ℤ → α} {s m : ℤ} (he : A.η f s = some m) :
    A.evaluate f s = A.marked f s m := by simp [evaluate, he]

theorem evaluate_unmarked {f : ℤ → α} {s : ℤ} (hη : A.η f s = none) :
    ∃ v, A.seed f (A.center s) = some v ∧ A.evaluate f s = A.unmarked f s v := by
  obtain ⟨v, hv⟩ := A.seed_of_no_marker hη
  exact ⟨v, hv, by simp [evaluate, hη, hv]⟩

def exceptional (f : ℤ → α) (s : ℤ) : Prop :=
  let R := A.evaluate f s
  R.regular = true ∧ (A.headFault f s ∨ A.clock (R.anchor - (s + A.lag)) ∈ A.badClock ∨ R.endFault)


theorem mismatch_found {f v : ℤ → α} {z limit q : ℤ} (h : mismatch f v z limit = some q) :
    MarkerSearch.FirstAfter {x | f x ≠ v x} z q ∧ q < limit := by
  obtain ⟨h₀, h₁⟩ := MarkerSearch.search_some.mp h
  exact ⟨h₀, by omega⟩

theorem mismatch_same_after {f v : ℤ → α} {z l l' q q' : ℤ}
    (h : mismatch f v z l = some q) (h' : mismatch f v z l' = some q') : q = q' :=
  MarkerSearch.firstAfter_unique (mismatch_found h).1 (mismatch_found h').1

theorem mismatch_found_after_none {f v : ℤ → α} {z l l' q : ℤ}
    (h : mismatch f v z l = none) (h' : mismatch f v z l' = some q) : l ≤ q := by
  obtain ⟨⟨hm, hz, _⟩, _⟩ := mismatch_found h'
  by_contra hc
  exact MarkerSearch.search_none.mp h q hm hz (by omega)

theorem mismatch_keep {f v : ℤ → α} {z l l' q : ℤ}
    (h : mismatch f v z l = some q) (hq : q < l') : mismatch f v z l' = some q :=
  MarkerSearch.search_some.mpr ⟨(mismatch_found h).1, by omega⟩

structure Bounds (A : Parameters α V) : Prop where
  stride_pos : 0 < A.scale.stride
  width : A.scale.width = A.scale.modulus * A.scale.stride
  normalization : ∀ v s, s - A.normalizationBound ≤ A.normalize v s ∧ A.normalize v s ≤ s
  bound_nonneg : 0 ≤ A.normalizationBound
  bound_le_width : A.normalizationBound ≤ A.scale.width
  contact : ∀ f s b, A.contactBase f s = some b →
    s - 5 * A.scale.width ≤ b ∧ b ≤ s + A.scale.width

theorem Bounds.width_pos (H : A.Bounds) : 0 < A.scale.width := by
  have hB : 0 < A.scale.modulus := A.same_modulus ▸ A.searches.B_pos
  rw [H.width]
  exact mul_pos hB H.stride_pos

private theorem marked_bounds (H : A.Bounds) (f : ℤ → α) (s m : ℤ) :
    A.scale.restartLength - 11 * A.scale.width ≤ (A.marked f s m).ending - s ∧
      (A.marked f s m).ending - s ≤ A.scale.restartLength + 4 * A.scale.width := by
  let v₀ := A.scale.markedBase s m
  let w := A.adjustmentSeed f (m + A.auxiliary)
  let v := (w.map (fun c => A.normalize c v₀)).getD v₀
  have hw : 0 < A.scale.width := H.width_pos A
  have h₀ : 0 ≤ A.scale.roundState (m - s) := Int.emod_nonneg _ hw.ne'
  have h₁ : A.scale.roundState (m - s) < A.scale.width := Int.emod_lt_of_pos _ hw
  have hbase : v₀ - A.normalizationBound ≤ v ∧ v ≤ v₀ := by
    cases h : w with
    | none =>
      simp only [v, h, Option.map_none, Option.getD_none, le_refl, and_true]
      exact sub_le_self _ H.bound_nonneg
    | some c => simpa only [v, h, Option.map_some, Option.getD_some] using H.normalization c v₀
  have hnorm := H.bound_le_width
  have hv₀ : s - 3 * A.scale.width ≤ v₀ ∧ v₀ < s - 2 * A.scale.width := by
    dsimp only [v₀, EpisodeEndpoint.Scale.markedBase]
    omega
  change A.scale.restartLength - 11 * A.scale.width ≤
      A.scale.markedEnd v (w.bind fun c => A.nextMismatch f c (m + A.auxiliary) v) - s ∧
      A.scale.markedEnd v (w.bind fun c => A.nextMismatch f c (m + A.auxiliary) v) - s ≤ _
  cases w.bind (fun c => A.nextMismatch f c (m + A.auxiliary) v) with
  | none =>
    simp only [EpisodeEndpoint.Scale.markedEnd]
    omega
  | some q =>
    simp only [EpisodeEndpoint.Scale.markedEnd, EpisodeEndpoint.Scale.stop]
    split_ifs <;> omega

private theorem restart_bounds (H : A.Bounds) (f v : ℤ → α) (s : ℤ)
    (hr : ∀ q, A.nextMismatch f v (A.center s) (A.normalize v s) = some q →
      A.scale.unmarkedEnd (A.normalize v s) q = none) :
    A.scale.restartLength - 11 * A.scale.width ≤ (A.restart f s v (A.normalize v s)).ending - s ∧
      (A.restart f s v (A.normalize v s)).ending - s ≤ A.scale.restartLength + 4 * A.scale.width := by
  let sstar := A.normalize v s
  let base := if A.headFault f s then sstar else (A.contactBase f s).getD sstar
  have hw : 0 < A.scale.width := H.width_pos A
  have hsstar := H.normalization v s
  have hU := H.bound_le_width
  have hbase : s - 5 * A.scale.width ≤ base ∧ base ≤ s + A.scale.width := by
    unfold base
    split_ifs
    · dsimp only [sstar]
      omega
    · cases hx : A.contactBase f s with
      | none =>
        simp only [Option.getD_none, sstar]
        omega
      | some b =>
        exact H.contact f s b hx
  let q := A.nextMismatch f v (A.center s) base
  change A.scale.restartLength - 11 * A.scale.width ≤ A.scale.restartEnd base q - s ∧
    A.scale.restartEnd base q - s ≤ _
  cases hq : q with
  | none =>
    simp only [EpisodeEndpoint.Scale.restartEnd]
    omega
  | some x =>
    have hX : A.nextMismatch f v (A.center s) base = some x := hq
    have hlow : A.scale.restartLength - 20 * A.scale.width ≤ x - sstar := by
      cases he : A.nextMismatch f v (A.center s) sstar with
      | none =>
        have h := mismatch_found_after_none he hX
        dsimp only [EpisodeEndpoint.Scale.stop] at h
        omega
      | some y =>
        have h := mismatch_same_after he hX
        subst y
        have hr' := hr x he
        change A.scale.unmarkedEnd sstar x = none at hr'
        have hu : A.scale.upper ((x - sstar) % A.scale.modulus) ≤ x - sstar := by
          by_contra! hu
          by_cases hl : x - sstar < A.scale.lower ((x - sstar) % A.scale.modulus)
          · simp [EpisodeEndpoint.Scale.unmarkedEnd, hl] at hr'
          · simp [EpisodeEndpoint.Scale.unmarkedEnd, hl, hu] at hr'
        have hB : 0 < A.scale.modulus := A.same_modulus ▸ A.searches.B_pos
        have hres : 0 ≤ (x-sstar) % A.scale.modulus * A.scale.stride :=
          mul_nonneg (Int.emod_nonneg _ hB.ne') H.stride_pos.le
        dsimp only [EpisodeEndpoint.Scale.upper] at hu
        omega
    simp only [EpisodeEndpoint.Scale.restartEnd, EpisodeEndpoint.Scale.stop]
    dsimp only [sstar] at hlow
    split_ifs <;> omega

/-- Terminal evaluation consumes a word in the interval specified by the paper. -/
theorem length_bounds (H : A.Bounds) (f : ℤ → α) (s : ℤ) :
    A.scale.restartLength - 11 * A.scale.width ≤ (A.evaluate f s).ending - s ∧
      (A.evaluate f s).ending - s ≤ A.scale.restartLength + 4 * A.scale.width := by
  cases hη : A.η f s with
  | some m =>
    rw [A.evaluate_marked hη]
    exact A.marked_bounds H f s m
  | none =>
    obtain ⟨v, _, he⟩ := A.evaluate_unmarked hη
    rw [he]
    cases hq : A.nextMismatch f v (A.center s) (A.normalize v s) with
    | none =>
      simp only [unmarked, hq]
      exact A.restart_bounds H f v s (fun q he => by rw [hq] at he; cases he)
    | some q =>
      cases h : A.scale.unmarkedEnd (A.normalize v s) q with
      | none =>
        simp only [unmarked, hq, h]
        exact A.restart_bounds H f v s (fun x hx => by
          rw [hq] at hx
          obtain rfl := Option.some.inj hx
          exact h)
      | some e =>
        simp only [unmarked, hq, h]
        have hB : 0 < A.scale.modulus := A.same_modulus ▸ A.searches.B_pos
        have hU := H.bound_le_width
        have hnorm := H.normalization v s
        have hband : 0 ≤ ((q - A.normalize v s) % A.scale.modulus) * A.scale.stride ∧
            ((q - A.normalize v s) % A.scale.modulus) * A.scale.stride < A.scale.width := by
          refine ⟨mul_nonneg (Int.emod_nonneg _ hB.ne') H.stride_pos.le, ?_⟩
          rw [H.width]
          exact mul_lt_mul_of_pos_right (Int.emod_lt_of_pos _ hB) H.stride_pos
        exact A.scale.regular_unmarked_bounds (H.width_pos A) (by omega) hband h


/-- The suffix-side terminal read makes no use of a restart contact. -/
noncomputable def regularRead (f : ℤ → α) (s : ℤ) : Option (ℤ × ℤ) :=
  match A.η f s with
  | some m => some ((A.marked f s m).anchor, (A.marked f s m).ending)
  | none => (A.seed f (A.center s)).bind fun v =>
    (A.nextMismatch f v (A.center s) (A.normalize v s)).bind fun q =>
      (A.scale.unmarkedEnd (A.normalize v s) q).map fun b =>
        ((A.ζ f s).getD (A.adjustedAnchor f v q), b)

theorem regularRead_evaluate (f : ℤ → α) (s : ℤ) :
    A.regularRead f s = if (A.evaluate f s).regular
      then some ((A.evaluate f s).anchor, (A.evaluate f s).ending) else none := by
  cases hη : A.η f s with
  | some m => simp [regularRead, evaluate, hη, marked]
  | none =>
    obtain ⟨v, hv, hev⟩ := A.evaluate_unmarked hη
    rw [hev]
    cases hq : A.nextMismatch f v (A.center s) (A.normalize v s) with
    | none => simp [regularRead, hη, hv, unmarked, hq, restart]
    | some q =>
      cases he : A.scale.unmarkedEnd (A.normalize v s) q with
      | none => simp [regularRead, hη, hv, unmarked, hq, he, restart]
      | some e => simp [regularRead, hη, hv, unmarked, hq, he]

structure Visible (A : Parameters α V) (s l b : ℤ) : Prop where
  search : A.searches.Visible l b (A.center s)
  aux_left : l ≤ A.center s - (A.searches.d + (A.searches.B - 1) * A.searches.S) + A.auxiliary
  aux_right : A.center s + (A.searches.d + (A.searches.B - 1) * A.searches.S) +
    A.auxiliary + A.adjustLength ≤ b
  end_right : s + A.scale.stop + A.adjustLength ≤ b

private theorem marked_congr (H : A.Bounds) {f f' : ℤ → α} {s l b m : ℤ}
    (hvis : A.Visible s l b) (he : AgreesOn f f' l b) (hm : A.η f s = some m)
    (hz : A.ζ f s = A.ζ f' s) : A.marked f s m = A.marked f' s m := by
  have hel := ((EndSearch.search_some A.searches.B_pos A.searches.S_nonneg).mp hm).1
  have hmb := abs_le.mp (hel.2.trans (EndSearch.width_bounds A.searches.B_pos A.searches.S_nonneg).2)
  have hsL := hvis.aux_left
  have hsR := hvis.aux_right
  have hL : l ≤ m + A.auxiliary := by omega
  have hR : m + A.auxiliary + A.adjustLength ≤ b := by omega
  have hSeed := A.adjustmentSeed_congr (z := m + A.auxiliary)
    (fun z hz hz' => he z (hL.trans hz) (hz'.trans_le hR))
  unfold marked
  rw [← hSeed, hz]
  cases A.adjustmentSeed f (m + A.auxiliary) with
  | none =>
    simp
  | some c =>
    simp only [Option.map_some, Option.getD_some, Option.bind_some]
    let v₀ := A.scale.markedBase s m
    let v := A.normalize c v₀
    have h₀ : v₀ ≤ s := by
      have hp := Int.emod_lt_of_pos ((m-s) - ((m-s) % A.scale.modulus) * A.scale.stride) (H.width_pos A)
      dsimp [v₀, EpisodeEndpoint.Scale.markedBase, EpisodeEndpoint.Scale.roundState]
      have := H.width_pos A
      omega
    have h₁ : v + A.scale.stop ≤ b := by
      have hd := (H.normalization c v₀).2
      have hEnd := hvis.end_right
      dsimp only [v]
      omega
    have hq : A.nextMismatch f c (m + A.auxiliary) v =
        A.nextMismatch f' c (m + A.auxiliary) v :=
      mismatch_congr (fun z hz hz' => he z (hL.trans hz) (hz'.trans_le h₁))
    change Result.mk _ _ _ _ (A.nextMismatch f c (m + A.auxiliary) v) _ _ _ = _
    simp only [v₀, v, hq]

/-- On the right of an outer cut, the common terminal rule only reads its visible windows. -/
theorem regularRead_congr (H : A.Bounds) {f f' : ℤ → α} {s l b : ℤ}
    (hvis : A.Visible s l b) (he : AgreesOn f f' l b) :
    A.regularRead f s = A.regularRead f' s := by
  have ⟨hη, hζ⟩ := A.searches.searches_congr hvis.search he
  change A.η f s = A.η f' s at hη
  change A.ζ f s = A.ζ f' s at hζ
  cases heη : A.η f s with
  | some m =>
    have heη' : A.η f' s = some m := hη.symm.trans heη
    simp only [regularRead, heη, heη', A.marked_congr H hvis he heη hζ]
  | none =>
    have heη' : A.η f' s = none := hη.symm.trans heη
    have hvL := hvis.search.2.2.1
    have hvR := hvis.search.2.2.2
    have hSeed := A.seed_congr (z := A.center s)
      (fun z hz hz' => he z (hvL.trans hz) (hz'.trans_le hvR))
    unfold regularRead
    rw [heη, heη', ← hSeed]
    cases A.seed f (A.center s) with
    | none => simp
    | some v =>
      simp only [Option.bind_some]
      let v₀ := A.normalize v s
      have h₀ : v₀ + A.scale.stop + A.adjustLength ≤ b := by
        have hh := (H.normalization v s).2
        have hV := hvis.end_right
        dsimp only [v₀]
        omega
      have hq : A.nextMismatch f v (A.center s) v₀ = A.nextMismatch f' v (A.center s) v₀ :=
        mismatch_congr (fun z hz hz' => he z (hvL.trans hz) (by omega))
      change ((A.nextMismatch f v (A.center s) v₀).bind _) =
        ((A.nextMismatch f' v (A.center s) v₀).bind _)
      rw [← hq]
      cases hq₀ : A.nextMismatch f v (A.center s) v₀ with
      | none => rfl
      | some q =>
        have hq' := mismatch_found hq₀
        have hqL : l ≤ q := hvL.trans hq'.1.2.1
        have hqR : q + A.adjustLength ≤ b := by omega
        have hAdj : A.adjustedAnchor f v q = A.adjustedAnchor f' v q := by
          have hSeed' := A.adjustmentSeed_congr (z := q) (fun z hz hz' => he z (hqL.trans hz) (hz'.trans_le hqR))
          simp only [adjustedAnchor, hSeed']
        simp only [Option.bind_some, hAdj, hζ]


/-- A successful regular read needs only its head windows and the letters up to
its reported end. The latter bound follows from the actual normalized base. -/
structure HeadVisible (A : Parameters α V) (s l b : ℤ) : Prop where
  search : A.searches.Visible l b (A.center s)
  aux_left : l ≤ A.center s - (A.searches.d + (A.searches.B - 1) * A.searches.S) + A.auxiliary
  aux_right : A.center s + (A.searches.d + (A.searches.B - 1) * A.searches.S) +
    A.auxiliary + A.adjustLength ≤ b

private theorem marked_stop_before_end (E : EpisodeEndpoint.Scale) (base : ℤ) (qo : Option ℤ)
    (hπ : 0 < E.width) : base+E.stop ≤ E.markedEnd base qo := by
  cases qo with
  | none =>
    change base+(E.restartLength-12*E.width) ≤ base+E.restartLength
    omega
  | some q =>
    unfold EpisodeEndpoint.Scale.markedEnd
    split <;> unfold EpisodeEndpoint.Scale.stop at * <;> omega

private theorem unmarked_stop_before_end (E : EpisodeEndpoint.Scale) {base q b : ℤ}
    (hπ : 0 < E.width) (hmod : 0 < E.modulus) (hstride : 0 < E.stride)
    (hx : E.unmarkedEnd base q = some b) : base+E.stop+2*E.width ≤ b := by
  simp only [EpisodeEndpoint.Scale.unmarkedEnd] at hx
  split at hx
  · have hr : 0 ≤ E.roundState (q-base) := Int.emod_nonneg _ hπ.ne'
    obtain rfl := Option.some.inj hx
    unfold EpisodeEndpoint.Scale.stop
    omega
  · rename_i hlo
    split at hx
    · obtain rfl := Option.some.inj hx
      have hr := mul_nonneg (Int.emod_nonneg (q-base) hmod.ne') hstride.le
      unfold EpisodeEndpoint.Scale.lower at hlo
      unfold EpisodeEndpoint.Scale.stop
      omega
    · simp at hx

set_option maxHeartbeats 1100000 in
theorem regularRead_congr_success (H : A.Bounds) {f f' : ℤ → α} {s l b Q : ℤ}
    (hvis : A.HeadVisible s l b) (hAdj : (A.adjustLength : ℤ) ≤ 2*A.scale.width)
    (he : AgreesOn f f' l b) (hr : A.regularRead f s = some (Q,b)) :
    A.regularRead f' s = some (Q,b) := by
  have ⟨heη,heζ⟩ := A.searches.searches_congr hvis.search he
  change A.η f s = A.η f' s at heη
  change A.ζ f s = A.ζ f' s at heζ
  have hπ := H.width_pos A
  cases hη : A.η f s with
  | some m =>
    have hη' := heη.symm.trans hη
    simp only [regularRead,hη] at hr
    simp only [regularRead,hη']
    have hb := congrArg Prod.snd (Option.some.inj hr)
    have hm := ((EndSearch.search_some A.searches.B_pos A.searches.S_nonneg).mp hη).1
    obtain ⟨hml,hmr⟩ := abs_le.mp (hm.2.trans (EndSearch.width_bounds A.searches.B_pos A.searches.S_nonneg).2)
    let z := m+A.auxiliary
    have hL : l ≤ z := by dsimp [z]; have := hvis.aux_left; omega
    have hR : z+A.adjustLength ≤ b := by dsimp [z]; have := hvis.aux_right; omega
    have hSeed := A.adjustmentSeed_congr (z := z) (fun x hx hx' => he x (hL.trans hx) (hx'.trans_le hR))
    have hEq : A.marked f s m = A.marked f' s m := by
      unfold marked at hb ⊢
      change A.adjustmentSeed f (m+A.auxiliary) = A.adjustmentSeed f' (m+A.auxiliary) at hSeed
      change _ = b at hb
      simp only [← hSeed,← heζ]
      cases hv : A.adjustmentSeed f z with
      | none => rfl
      | some v =>
        let base := A.normalize v (A.scale.markedBase s m)
        have hv' : A.adjustmentSeed f (m+A.auxiliary) = some v := hv
        simp only [hv',Option.map_some,Option.getD_some,Option.bind_some] at hb ⊢
        change A.scale.markedEnd base (A.nextMismatch f v z base) = b at hb
        have hstop : base+A.scale.stop ≤ b := hb ▸ marked_stop_before_end A.scale base _ hπ
        have hq : A.nextMismatch f v z base = A.nextMismatch f' v z base :=
          mismatch_congr (fun x hx hx' => he x (hL.trans hx) (hx'.trans_le hstop))
        exact congrArg (fun q => Result.mk true (some m) (some v) base q
          ((A.ζ f s).getD m) (A.scale.markedEnd base q) False) hq
    rw [←hEq]
    exact hr
  | none =>
    have hη' := heη.symm.trans hη
    have hL := hvis.search.2.2.1
    have hR := hvis.search.2.2.2
    have hSeed := A.seed_congr (z := A.center s) (fun x hx hx' => he x (hL.trans hx) (hx'.trans_le hR))
    simp only [regularRead,hη] at hr
    simp only [regularRead,hη',←hSeed]
    cases hv : A.seed f (A.center s) with
    | none => simp [hv] at hr
    | some v =>
      simp only [hv,Option.bind_some] at hr
      simp only [Option.bind_some]
      let base := A.normalize v s
      cases hq : A.nextMismatch f v (A.center s) base with
      | none => simp [base,hq] at hr
      | some q =>
        cases hx : A.scale.unmarkedEnd base q with
        | none => simp [base,hq,hx] at hr
        | some b' =>
          have hEnd : b' = b := by
            have hh : some ((A.ζ f s).getD (A.adjustedAnchor f v q),b') = some (Q,b) := by
              simpa only [base,hq,hx,Option.bind_some,Option.map_some] using hr
            exact congrArg Prod.snd (Option.some.inj hh)
          subst b'
          have hmod : 0 < A.scale.modulus := A.same_modulus ▸ A.searches.B_pos
          have hStop := unmarked_stop_before_end A.scale hπ hmod H.stride_pos hx
          have hq' : A.nextMismatch f v (A.center s) base = A.nextMismatch f' v (A.center s) base :=
            mismatch_congr (fun x hx hx' => he x (hL.trans hx) (by omega))
          have hf := mismatch_found hq
          have hAux := A.adjustmentSeed_congr (z := q)
            (fun x hx hx' => he x (hL.trans (hf.1.2.1.trans hx)) (by omega))
          have hAnchor : A.adjustedAnchor f v q = A.adjustedAnchor f' v q := by
            simp only [adjustedAnchor,hAux]
          rw [←hq',hq]
          simpa only [base,hq,hx,Option.bind_some,Option.map_some,heζ,hAnchor] using hr


theorem restart_congr (H : A.Bounds) {f f' : ℤ → α} {s l b : ℤ} {v : ℤ → α}
    (hz : l ≤ A.center s) (hstop : s + A.scale.width + A.scale.stop ≤ b)
    (he : AgreesOn f f' l b) (hhead : A.headFault f s ↔ A.headFault f' s)
    (hcontact : A.contactBase f s = A.contactBase f' s) :
    A.restart f s v (A.normalize v s) = A.restart f' s v (A.normalize v s) := by
  let sstar := A.normalize v s
  let base := if A.headFault f s then sstar else (A.contactBase f s).getD sstar
  have hbase : base ≤ s + A.scale.width := by
    have hsstar := (H.normalization v s).2
    have hw := H.width_pos A
    unfold base
    split_ifs
    · exact hsstar.trans (by omega)
    · cases hx : A.contactBase f s with
      | none => exact hsstar.trans (by omega)
      | some b => exact (H.contact f s b hx).2
  have hq : A.nextMismatch f v (A.center s) base = A.nextMismatch f' v (A.center s) base :=
    mismatch_congr (fun x hx hx' => he x (hz.trans hx) (by omega))
  have hb : (if A.headFault f' s then sstar else (A.contactBase f' s).getD sstar) = base := by
    unfold base
    rw [← hhead, ← hcontact]
  unfold restart
  change Result.mk _ _ _ base (A.nextMismatch f v (A.center s) base) _ _ _ = _
  rw [hq]
  simp only [sstar] at hb
  rw [hb]

theorem evaluate_congr (H : A.Bounds) {f f' : ℤ → α} {s l b : ℤ}
    (hvis : A.Visible s l b) (hstop : s + A.scale.width + A.scale.stop ≤ b)
    (he : AgreesOn f f' l b) (hhead : A.headFault f s ↔ A.headFault f' s)
    (hcontact : A.contactBase f s = A.contactBase f' s) :
    A.evaluate f s = A.evaluate f' s := by
  have ⟨heta, hzeta⟩ := A.searches.searches_congr hvis.search he
  change A.η f s = A.η f' s at heta
  change A.ζ f s = A.ζ f' s at hzeta
  cases hη : A.η f s with
  | some m =>
    have hη' : A.η f' s = some m := heta.symm.trans hη
    rw [A.evaluate_marked hη, A.evaluate_marked hη']
    exact A.marked_congr H hvis he hη hzeta
  | none =>
    have hη' : A.η f' s = none := heta.symm.trans hη
    have hvL := hvis.search.2.2.1
    have hvR := hvis.search.2.2.2
    obtain ⟨v, hv, hvEval⟩ := A.evaluate_unmarked hη
    have hSeed := A.seed_congr (z := A.center s)
      (fun z hz hz' => he z (hvL.trans hz) (hz'.trans_le hvR))
    have hv' : A.seed f' (A.center s) = some v := hSeed.symm.trans hv
    have hvEval' : A.evaluate f' s = A.unmarked f' s v := by simp [evaluate, hη', hv']
    rw [hvEval, hvEval']
    have hrestart := A.restart_congr H hvL hstop he hhead hcontact (v := v)
    let v₀ := A.normalize v s
    have h₀ : v₀ + A.scale.stop + A.adjustLength ≤ b := by
      have h := (H.normalization v s).2
      have h' := hvis.end_right
      dsimp only [v₀]
      omega
    have hq : A.nextMismatch f v (A.center s) v₀ = A.nextMismatch f' v (A.center s) v₀ :=
      mismatch_congr (fun z hz hz' => he z (hvL.trans hz) (by omega))
    cases hq₀ : A.nextMismatch f v (A.center s) v₀ with
    | none =>
      have hq' := hq.symm.trans hq₀
      change A.nextMismatch f v (A.center s) (A.normalize v s) = none at hq₀
      change A.nextMismatch f' v (A.center s) (A.normalize v s) = none at hq'
      simpa only [unmarked, hq₀, hq'] using hrestart
    | some q =>
      have hq₁ := hq.symm.trans hq₀
      have hq' := mismatch_found hq₀
      have hqL : l ≤ q := hvL.trans hq'.1.2.1
      have hqR : q + A.adjustLength ≤ b := by omega
      have hAdj : A.adjustedAnchor f v q = A.adjustedAnchor f' v q := by
        have hSeed' := A.adjustmentSeed_congr (z := q) (fun z hz hz' => he z (hqL.trans hz) (hz'.trans_le hqR))
        simp only [adjustedAnchor, hSeed']
      change A.nextMismatch f v (A.center s) (A.normalize v s) = some q at hq₀
      change A.nextMismatch f' v (A.center s) (A.normalize v s) = some q at hq₁
      simp only [unmarked, hq₀, hq₁, hzeta, hAdj, hrestart]

noncomputable def streamOf [Nonempty α] (w : List α) : ℤ → α :=
  (WordIntervals.realizes_exists w 0).choose

theorem streamOf_realizes [Nonempty α] (w : List α) :
    WordIntervals.Realizes w 0 (streamOf w) := (WordIntervals.realizes_exists w 0).choose_spec

/-- A finite word determines the terminal decision by its bounded leading window. -/
noncomputable def episodeDecision [Nonempty α] (H : A.Bounds) (head : ℕ)
    (hhead₀ : 0 < head) (hhead₁ : (head : ℤ) ≤ A.scale.restartLength - 11*A.scale.width) :
    EpisodeDecision α where
  head := head
  maxLength := (A.scale.restartLength + 4*A.scale.width).toNat
  head_pos := hhead₀
  kind w := (A.evaluate (streamOf w) 0).regular
  length w := (A.evaluate (streamOf w) 0).ending.toNat
  bounds w _ := by
    have h := A.length_bounds H (streamOf w) 0
    have hk := H.width_pos A
    have h0 : (0 : ℤ) ≤ (A.evaluate (streamOf w) 0).ending := by omega
    refine ⟨?_, Int.toNat_le_toNat (by omega)⟩
    have hcast := Int.toNat_of_nonneg h0
    exact_mod_cast (show (head : ℤ) ≤ ((A.evaluate (streamOf w) 0).ending.toNat : ℤ) by omega)


theorem small_absent_of_large_absent {f : ℤ → α} {s : ℤ}
    (hwide : (A.searches.B - 1) * A.searches.S ≤ 2 * A.searches.d)
    (hζ : A.ζ f s = none) : A.η f s = none := by
  by_contra hη
  apply (EndSearch.nested A.searches.B_pos A.searches.S_nonneg (H := 0)
    (by linarith) (by simp) hη) hζ

theorem mismatch_common_seed {f : ℤ → α} {s t l l' q q' : ℤ} {v v' : ℤ → α}
    (h₁ : A.seed f (A.center s) = some v) (h₂ : A.seed f (A.center t) = some v')
    (hnear : (A.searches.d : ℤ) ^ 2 ≤ A.searches.K - |A.center s - A.center t|)
    (hq : mismatch f v (A.center s) l = some q)
    (hq' : mismatch f v' (A.center t) l' = some q') : v = v' ∧ q = q' := by
  have he := A.overlap_seeds h₁ h₂ hnear
  subst v'
  refine ⟨rfl, ?_⟩
  have hs := ((A.seed_spec).mp h₁).2
  have ht := ((A.seed_spec).mp h₂).2
  obtain ⟨⟨hqs, hq₀, hq₁⟩, _⟩ := mismatch_found hq
  obtain ⟨⟨hqt, hq'₀, hq'₁⟩, _⟩ := mismatch_found hq'
  have hdist := sq_nonneg (A.searches.d : ℤ)
  have hK : |A.center s - A.center t| ≤ A.searches.K := by omega
  obtain ⟨hK₁, hK₂⟩ := abs_le.mp hK
  have ha : A.center t ≤ q := by
    by_contra hn
    exact hqs (hs q hq₀ (by omega))
  have hb : A.center s ≤ q' := by
    by_contra hn
    exact hqt (ht q' hq'₀ (by omega))
  exact le_antisymm (hq₁ q' hqt hb) (hq'₁ q hqs ha)

/-- When the endpoint fault holds, the primary seed and first disagreement
account for the fault. -/
theorem endpoint_fault_data {f : ℤ → α} {s : ℤ} (h : (A.evaluate f s).endFault) :
    ∃ v q, A.seed f (A.center s) = some v ∧
      A.nextMismatch f v (A.center s) (A.normalize v s) = some q ∧
      A.scale.ordinaryFault A.span A.normalizationBound (decide (A.normalize v s = s))
        (q - A.normalize v s) := by
  cases hη : A.η f s with
  | some m => simp [evaluate, hη, marked] at h
  | none =>
    obtain ⟨v, hv, hev⟩ := A.evaluate_unmarked hη
    rw [hev] at h
    cases hq : A.nextMismatch f v (A.center s) (A.normalize v s) with
    | none => simp [unmarked, hq, restart] at h
    | some q =>
      cases hb : A.scale.unmarkedEnd (A.normalize v s) q with
      | none => simp [unmarked, hq, hb, restart] at h
      | some b =>
        exact ⟨v, q, hv, hq, by simpa [unmarked, hq, hb] using h⟩

theorem unmarked_anchor_data {f : ℤ → α} {s : ℤ}
    (hwide : (A.searches.B - 1) * A.searches.S ≤ 2 * A.searches.d)
    (hζ : A.ζ f s = none) (hr : (A.evaluate f s).regular = true) :
    ∃ v q, A.seed f (A.center s) = some v ∧
      A.nextMismatch f v (A.center s) (A.normalize v s) = some q ∧
      (A.evaluate f s).anchor = A.adjustedAnchor f v q := by
  obtain ⟨v, hv, hev⟩ := A.evaluate_unmarked (A.small_absent_of_large_absent hwide hζ)
  rw [hev] at hr
  cases hq : A.nextMismatch f v (A.center s) (A.normalize v s) with
  | none => simp [unmarked, hq, restart] at hr
  | some q =>
    cases hb : A.scale.unmarkedEnd (A.normalize v s) q with
    | none => simp [unmarked, hq, hb, restart] at hr
    | some b =>
      exact ⟨v, q, hv, hq, by simp [hev, unmarked, hq, hb, hζ]⟩


theorem terminal_returns_stable {f : ℤ → α} {s t : ℤ} (h : ¬ A.terminalUnstable f s)
    (hdiv : A.searches.B ∣ t - s) (hspan : |t-s| ≤ A.span) :
    A.η f t = A.η f s ∧ A.ζ f t = A.ζ f s := by
  have hs : A.center s + (t - s) = A.center t := by dsimp [center]; ring
  constructor
  · by_contra hn
    apply h
    exact Or.inl ⟨t-s, hdiv, hspan, by rw [hs]; exact fun he => hn he.symm⟩
  · by_contra hn
    apply h
    exact Or.inr ⟨t-s, hdiv, hspan, by rw [hs]; exact fun he => hn he.symm⟩

private theorem mismatch_start_move {f v : ℤ → α} {s t limit : ℤ}
    (h₁ : A.seed f (A.center s) = some v) (h₂ : A.seed f (A.center t) = some v)
    (hnear : |A.center s - A.center t| ≤ A.searches.K) :
    mismatch f v (A.center s) limit = mismatch f v (A.center t) limit := by
  apply MarkerSearch.search_ext
  intro q hq
  obtain ⟨hlo, hhi⟩ := abs_le.mp hnear
  have hs := ((A.seed_spec).mp h₁).2
  have ht := ((A.seed_spec).mp h₂).2
  constructor
  · rintro ⟨hqs, hlim⟩
    refine ⟨?_, hlim⟩
    by_contra hn
    exact hq (hs q hqs (by omega))
  · rintro ⟨hqt, hlim⟩
    refine ⟨?_, hlim⟩
    by_contra hn
    exact hq (ht q hqt (by omega))

private theorem marked_round_clear (H : A.Bounds) {f : ℤ → α} {s m : ℤ}
    (hm : A.η f s = some m) (h : ¬ A.markerRoundingFault f s) :
    A.span < A.scale.roundState (m-s) ∧
      A.scale.roundState (m-s) < A.scale.width - A.span := by
  let x := m - s - ((m-s) % A.scale.modulus) * A.scale.stride
  change A.span < x % A.scale.width ∧ x % A.scale.width < A.scale.width - A.span
  have hW := H.width_pos A
  have h₀ := Int.emod_nonneg x hW.ne'
  have h₁ := Int.emod_lt_of_pos x hW
  have he := Int.emod_add_mul_ediv x A.scale.width
  constructor
  · by_contra! hn
    apply h
    refine ⟨m, hm, x/A.scale.width, ?_⟩
    rw [show x - x/A.scale.width * A.scale.width = x % A.scale.width by rw [mul_comm]; omega,
      abs_of_nonneg h₀]
    exact hn
  · by_contra! hn
    apply h
    refine ⟨m, hm, x/A.scale.width+1, ?_⟩
    rw [show x - (x/A.scale.width+1) * A.scale.width = x % A.scale.width - A.scale.width by
      rw [add_mul, one_mul, mul_comm (x/A.scale.width)]; omega, abs_of_neg (by omega)]
    omega

/-- Every hypothesis in the common receiver guard gives the same regular endpoint
when its origin is a nearby shift by a multiple of the endpoint modulus. -/
theorem regularRead_shift_good (H : A.Bounds) {f : ℤ → α} {s t Q b : ℤ}
    (hdiv : A.searches.B ∣ t-s) (hspan : |t-s| ≤ A.span)
    (hover : (A.searches.d : ℤ) ^ 2 ≤ A.searches.K - |A.center s - A.center t|)
    (hnorm : ∀ v u, A.scale.modulus ∣ A.normalize v u - u)
    (hhead : ¬ A.headFault f s) (hend : ¬ (A.evaluate f s).endFault)
    (hreg : A.regularRead f s = some (Q,b)) :
    A.regularRead f t = some (Q,b) := by
  have hstab := A.terminal_returns_stable (fun h => hhead (Or.inl h)) hdiv hspan
  have hdiv₀ : A.scale.modulus ∣ t-s := A.same_modulus ▸ hdiv
  cases hη : A.η f s with
  | some m =>
    have hη' : A.η f t = some m := hstab.1.trans hη
    have hmod : (m-t) % A.scale.modulus = (m-s) % A.scale.modulus := by
      apply Int.modEq_iff_dvd.mpr
      convert hdiv₀ using 1
      ring
    have hclear := A.marked_round_clear H hη (fun h => hhead (Or.inr (Or.inr (Or.inl h))))
    have hbase := A.scale.markedBase_shift hspan hmod hclear.1 hclear.2
    have hmarked : A.marked f t m = A.marked f s m := by
      unfold marked
      rw [hbase, hstab.2]
    simpa only [regularRead, hη', hmarked] using (show
      some ((A.marked f s m).anchor, (A.marked f s m).ending) = some (Q,b) from by
        simpa only [regularRead, hη] using hreg)
  | none =>
    have hη' : A.η f t = none := hstab.1.trans hη
    obtain ⟨v, hv, hev⟩ := A.evaluate_unmarked hη
    obtain ⟨v', hv', _⟩ := A.evaluate_unmarked hη'
    have hvv := A.overlap_seeds hv hv' hover
    subst v'
    let a := A.normalize v s
    let a' := A.normalize v t
    cases hq : A.nextMismatch f v (A.center s) a with
    | none =>
      change A.nextMismatch f v (A.center s) (A.normalize v s) = none at hq
      simp [regularRead, hη, hv, hq] at hreg
    | some q =>
      cases hb : A.scale.unmarkedEnd a q with
      | none =>
        change A.scale.unmarkedEnd (A.normalize v s) q = none at hb
        change A.nextMismatch f v (A.center s) (A.normalize v s) = some q at hq
        simp [regularRead, hη, hv, hq, hb] at hreg
      | some e =>
        have hw := H.width_pos A
        have ha := H.normalization v s
        have ha' := H.normalization v t
        change s - A.normalizationBound ≤ a ∧ a ≤ s at ha
        change t - A.normalizationBound ≤ a' ∧ a' ≤ t at ha'
        have ⟨hlo, hhi⟩ := abs_le.mp hspan
        have hshift : -(A.span + A.normalizationBound) ≤ (q-a') - (q-a) ∧
            (q-a') - (q-a) ≤ A.span + A.normalizationBound := by omega
        have hmod : (q-a') % A.scale.modulus = (q-a) % A.scale.modulus := by
          apply Int.modEq_iff_dvd.mpr
          have h₁ := dvd_sub (hnorm v t) (hnorm v s)
          have h₂ := dvd_add h₁ hdiv₀
          convert h₂ using 1
          dsimp [a, a']
          ring
        have hstd : decide (a=s) = true → -A.span ≤ (q-a') - (q-a) := by
          intro h
          simp only [decide_eq_true_eq] at h
          omega
        have hGood : ¬ A.scale.ordinaryFault A.span A.normalizationBound (decide (a=s)) (q-a) := by
          have heq : A.evaluate f s = A.unmarked f s v := hev
          rw [heq] at hend
          change A.nextMismatch f v (A.center s) (A.normalize v s) = some q at hq
          change A.scale.unmarkedEnd (A.normalize v s) q = some e at hb
          simpa only [unmarked, hq, hb] using hend
        let r := q-a
        let u := r % A.scale.modulus
        have hreg' : r < A.scale.upper u := by
          by_contra! h
          have hlo' : ¬ r < A.scale.lower u := by
            dsimp only [EpisodeEndpoint.Scale.lower, EpisodeEndpoint.Scale.upper] at h ⊢
            omega
          change (if r < A.scale.lower u then _ else if r < A.scale.upper u then _ else none) = _ at hb
          simp [hlo'] at hb
          exact False.elim ((not_lt_of_ge h) hb.1)
        have hb' : A.scale.unmarkedEnd a' q = some e :=
          (A.scale.unmarkedEnd_shift (decide (a=s)) hreg' hmod hshift hstd hGood).trans hb
        have hqU : q-a' < A.scale.upper u := by
          have haU : r < A.scale.upper u - (A.span + A.normalizationBound) :=
            lt_of_not_ge (fun h => hGood (Or.inr (Or.inl ⟨h,hreg'⟩)))
          change q-a < _ at haU
          omega
        have hqW : q < a' + A.scale.stop := by
          have hB : 0 < A.scale.modulus := A.same_modulus ▸ A.searches.B_pos
          have hu : u * A.scale.stride < A.scale.width := by
            rw [H.width]
            exact mul_lt_mul_of_pos_right (Int.emod_lt_of_pos _ hB) H.stride_pos
          dsimp only [EpisodeEndpoint.Scale.upper] at hqU
          dsimp only [EpisodeEndpoint.Scale.stop]
          omega
        have hΩ : |A.center s - A.center t| ≤ A.searches.K := by
          have := sq_nonneg (A.searches.d : ℤ)
          omega
        have hq' : A.nextMismatch f v (A.center t) a' = some q := by
          change mismatch f v (A.center t) (a' + A.scale.stop) = some q
          rw [← A.mismatch_start_move hv hv' hΩ]
          exact mismatch_keep hq hqW
        change A.nextMismatch f v (A.center t) (A.normalize v t) = some q at hq'
        change A.nextMismatch f v (A.center s) (A.normalize v s) = some q at hq
        change A.scale.unmarkedEnd (A.normalize v t) q = some e at hb'
        change A.scale.unmarkedEnd (A.normalize v s) q = some e at hb
        simpa only [regularRead, hη', hv', hq', hb', hstab.2, Option.bind_some, Option.map_some] using
          (show some ((A.ζ f s).getD (A.adjustedAnchor f v q), e) = some (Q,b) from by
            simpa only [regularRead, hη, hv, hq, hb, Option.bind_some, Option.map_some] using hreg)


theorem headFault_congr {f f' : ℤ → α} {s l b : ℤ} (hspan : 0 ≤ A.span)
    (hv : ∀ v, |v| ≤ A.span → A.searches.Visible l b (A.center s + v))
    (he : AgreesOn f f' l b) (hL : A.localFault f (s+A.lag) ↔ A.localFault f' (s+A.lag)) :
    A.headFault f s ↔ A.headFault f' s := by
  have hV₀ : A.searches.Visible l b (A.center s) := by
    simpa only [abs_zero, add_zero] using hv 0 (by simpa only [abs_zero] using hspan)
  have ⟨hη,hζ⟩ := A.searches.searches_congr hV₀ he
  have hηShift (v : ℤ) (_ : A.searches.B ∣ v) (hv' : |v| ≤ A.span) :=
    (A.searches.searches_congr (hv v hv') he).1
  have hζShift (v : ℤ) (_ : A.searches.B ∣ v) (hv' : |v| ≤ A.span) :=
    (A.searches.searches_congr (hv v hv') he).2
  have hZη := EndSearch.unstable_congr hη hηShift
  have hZζ := EndSearch.unstable_congr hζ hζShift
  unfold headFault terminalUnstable markerRoundingFault
  change A.η f s = A.η f' s at hη
  change A.ζ f s = A.ζ f' s at hζ
  rw [hZη,hZζ,hη,hζ,hL]

/-- When the stated head windows are local, the resulting finite code agrees
with the physical terminal evaluation on every realization of an episode. -/
theorem episodeDecision_actual [Nonempty α] (H : A.Bounds) (head : ℕ)
    (hhead₀ : 0 < head) (hhead₁ : (head : ℤ) ≤ A.scale.restartLength-11*A.scale.width)
    (hvis : A.Visible 0 0 head) (hstop : A.scale.width + A.scale.stop ≤ head)
    (hhead : ∀ f f', AgreesOn f f' 0 head → (A.headFault f 0 ↔ A.headFault f' 0))
    (hcontact : ∀ f f', AgreesOn f f' 0 head → A.contactBase f 0 = A.contactBase f' 0)
    {w : List α} (hw : w ∈ (A.episodeDecision H head hhead₀ hhead₁).episodes)
    {f : ℤ → α} (hr : WordIntervals.Realizes w 0 f) :
    (A.evaluate f 0).ending = w.length ∧
      (A.evaluate f 0).regular =
        (A.episodeDecision H head hhead₀ hhead₁).kind (w.take head) := by
  let ft := streamOf (w.take head)
  have hf := streamOf_realizes (w.take head)
  have hAg : AgreesOn f ft 0 head := by
    have h := (hr.prefix (List.take_prefix head w)).agrees hf List.prefix_rfl
    have hlay : (w.take head).length = head := by
      have hh : head ≤ w.length := hw.1
      simp [List.length_take, Nat.min_eq_left hh]
    simpa only [zero_add, hlay] using h
  have hEq := A.evaluate_congr H hvis (by simpa only [zero_add] using hstop)
    hAg (hhead _ _ hAg) (hcontact _ _ hAg)
  have hw' : w.length = (A.evaluate ft 0).ending.toNat := hw.2
  have hnonneg : 0 ≤ (A.evaluate ft 0).ending := by
    have h := (A.length_bounds H ft 0).1
    omega
  have he : ((w.length : ℕ) : ℤ) = (A.evaluate ft 0).ending := by
    rw [hw', Int.toNat_of_nonneg hnonneg]
  exact ⟨hEq ▸ he.symm, congrArg Result.regular hEq⟩

end Parameters
end EpisodeTerminal
end StarHeight
