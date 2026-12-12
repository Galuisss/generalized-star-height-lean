module

public import StarHeight.DeepHead

@[expose] public section

namespace StarHeight.DeepFilter

open EpisodeTerminal.Parameters
open EpisodeDeep EpisodeTerminal OAI.GeneralizedStarHeight LocalMarkers
open scoped Classical

variable {α V ι : Type*} [AddCommGroup V]

/-- The index-dependent data visible to the receiver. -/
structure Positions (ι : Type*) where
  offset : ι → ℤ
  clockCorrection : ι → ℤ
  roundShift : ι → ℤ
  roundResidue : ι → ℤ
  row : ι → DeepHead.Row
  middle : ι → Bool

/-- The receiver's bounded search, using the input end when no
disagreement occurs and all adjustments when the final window is unavailable. -/
structure Observation where
  ending : ℤ
  mismatch : Option ℤ
  anchors : Finset ℤ

def Observation.position (O : Observation) : ℤ := O.mismatch.getD O.ending

noncomputable def observe (A : Parameters α V) (f v : ℤ → α) (k e bound : ℤ) :
    Observation :=
  let q := mismatch f v k e
  let p := q.getD e
  let anchors := if p + A.adjustLength ≤ e then {A.adjustedAnchor f v p} else Finset.Icc p (p + bound)
  ⟨e, q, anchors⟩

structure Scales where
  N : ℤ
  ell : ℤ
  G : ℤ
  tolerance : ℤ
  lag : ℤ

def Retains (C : Scales) (φ : ℤ →+ V) (W : Set V) (P : Positions ι)
    (k : ℤ) (O : Observation) (i : ι) : Prop :=
  ∃ anchor ∈ O.anchors,
    Retained φ W C.N C.ell C.G C.tolerance C.lag (P.offset i) {0, P.clockCorrection i}
      k O.position anchor

/-- Reject every candidate observed at an early sending offset. -/
def EarlyVeto (C : Scales) (φ : ℤ →+ V) (W : Set V) (early : Finset ℤ)
    (k : ℤ) (O : Observation) : Prop :=
  ∃ p ∈ early, ∃ anchor ∈ O.anchors,
    Retained φ W C.N C.ell (2 * C.G) C.tolerance C.lag p {0} k O.position anchor

def Decodes (C : Scales) (φ : ℤ →+ V) (W : Set V) (P : Positions ι) (indices : Finset ι)
    (early : Finset ℤ) (k : ℤ) (O : Observation) (i : ι) : Prop :=
  i ∈ indices ∧ Retains C φ W P k O i ∧
    (∀ j ∈ indices, Retains C φ W P k O j → j = i) ∧ ¬ EarlyVeto C φ W early k O

theorem decoded_is_sender {C : Scales} {φ : ℤ →+ V} {W : Set V} {P : Positions ι}
    {indices : Finset ι} {early : Finset ℤ} {k : ℤ} {O : Observation} {i j : ι}
    (h : Decodes C φ W P indices early k O i) (hj : j ∈ indices) (ht : Retains C φ W P k O j) :
    i = j := (h.2.2.1 j hj ht).symm

theorem retain_insert_blocks (C : Scales) (φ : ℤ →+ V) (W : Set V) (P : Positions ι)
    (hEll : C.ell ∣ C.N) (hPeriod : φ C.N = 0) (k j : ℤ) (O : Observation) (i : ι) :
    Retains C φ W P (k + j * C.N) O i ↔ Retains C φ W P k O i := by
  simp only [Retains]
  exact exists_congr (fun anchor => and_congr_right' (retained_insert_blocks φ W hEll hPeriod
    _ k O.position anchor j))

theorem earlyVeto_insert_blocks (C : Scales) (φ : ℤ →+ V) (W : Set V) (early : Finset ℤ)
    (hEll : C.ell ∣ C.N) (hPeriod : φ C.N = 0) (k j : ℤ) (O : Observation) :
    EarlyVeto C φ W early (k + j * C.N) O ↔ EarlyVeto C φ W early k O := by
  unfold EarlyVeto
  refine exists_congr (fun p => and_congr_right' ?_)
  exact exists_congr (fun anchor => and_congr_right' (retained_insert_blocks φ W hEll hPeriod
    _ k O.position anchor j))

theorem reconstructed_base {C : Scales} {P : Positions ι} {base k j : ℤ} {i : ι}
    (hk : k = base + P.offset i + j * C.N) : k - P.offset i = base + j * C.N := by omega

theorem reconstructed_distance {C : Scales} {P : Positions ι} {base k j : ℤ} {O : Observation} {i : ι}
    (hk : k = base + P.offset i + j * C.N) :
    O.position - k + P.offset i = O.position - base - j * C.N := by omega

theorem retains_near {C : Scales} {φ : ℤ →+ V} {W : Set V} {P : Positions ι}
    {k anchor : ℤ} {O : Observation} {i : ι} (ha : anchor ∈ O.anchors)
    (h : CloseMod C.N C.G (O.position - k + P.offset i)) :
    Retains C φ W P k O i := ⟨anchor, ha, .inl h⟩

theorem retains_rounding {C : Scales} {φ : ℤ →+ V} {W : Set V} {P : Positions ι}
    {k anchor : ℤ} {O : Observation} {i : ι} (ha : anchor ∈ O.anchors)
    (h : CloseMod C.ell C.tolerance (O.position - k + P.offset i)) :
    Retains C φ W P k O i := ⟨anchor, ha, .inr (.inl h)⟩

theorem retains_clock {C : Scales} {φ : ℤ →+ V} {W : Set V} {P : Positions ι}
    {k anchor c : ℤ} {O : Observation} {i : ι} (ha : anchor ∈ O.anchors)
    (hc : c = 0 ∨ c = P.clockCorrection i) (h : φ (anchor - k + P.offset i + c - C.lag) ∈ W) :
    Retains C φ W P k O i := ⟨anchor, ha, .inr (.inr ⟨c, by simpa using hc, h⟩)⟩

/-- Project a circular distance along a divisor of its modulus. -/
theorem close_of_dvd {p q D t : ℤ} (h : p ∣ q) (hc : CloseMod q D t) : CloseMod p D t := by
  obtain ⟨a, ha⟩ := hc
  obtain ⟨b, rfl⟩ := h
  refine ⟨a * b, ?_⟩
  rw [show a * (p * b) = (a * b) * p by ring] at ha
  exact ha

/-- A normalized-base endpoint fault triggers the receiver's rough rounding
test whenever the base change is small modulo the stride. -/
theorem rounding_retain_of_fault {E : EpisodeEndpoint.Scale} {U w D d r : ℤ}
    {standard : Bool} (hU : 0 ≤ U) (hw : 0 < E.width) (hN : E.width ∣ E.restartLength)
    (hEll : E.stride ∣ E.width) (hf : E.ordinaryFault w U standard r)
    (hShift : CloseMod E.stride d D) :
    CloseMod E.stride (w + U + d) (r - D) := by
  have hf' := close_of_dvd hEll (E.ordinaryFault_close hU hw hN hf)
  have h' := hf'.sub hShift
  have he : r - (r % E.modulus) * E.stride - D ≡ r - D [ZMOD E.stride] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show r - D - (r - (r % E.modulus) * E.stride - D) = (r % E.modulus) * E.stride by ring]
    exact dvd_mul_left _ _
  exact (CloseMod.congr he).mp h'

/-- A circularly separated offset cannot pass the rounding test at a
disagreement that is close to the cut in absolute distance. -/
theorem short_disagreement_excluded {ell D G offset lagDist : ℤ} (hlagDist : |lagDist| ≤ G)
    (hsep : ¬ CloseMod ell (D + G) offset) :
    ¬ CloseMod ell D (lagDist + offset) := by
  intro h
  apply hsep
  have h₀ : CloseMod ell G lagDist := ⟨0, by simpa using hlagDist⟩
  have h₁ := h.sub h₀
  simpa only [show lagDist + offset - lagDist = offset by ring] using h₁


theorem decodes_insert_blocks (C : Scales) (φ : ℤ →+ V) (W : Set V) (P : Positions ι)
    (indices : Finset ι) (early : Finset ℤ)
    (hEll : C.ell ∣ C.N) (hPeriod : φ C.N = 0) (k j : ℤ) (O : Observation) (i : ι) :
    Decodes C φ W P indices early (k + j * C.N) O i ↔ Decodes C φ W P indices early k O i := by
  simp only [Decodes, retain_insert_blocks C φ W P hEll hPeriod k j O,
    earlyVeto_insert_blocks C φ W early hEll hPeriod k j O]

theorem retains_anchor_mono {C : Scales} {φ : ℤ →+ V} {W : Set V} {P : Positions ι}
    {k : ℤ} {O O' : Observation} {i : ι} (hPos : O.position = O'.position)
    (hAnchors : O.anchors ⊆ O'.anchors) (hi : Retains C φ W P k O i) :
    Retains C φ W P k O' i := by
  obtain ⟨anchor, ha, h⟩ := hi
  exact ⟨anchor, hAnchors ha, hPos ▸ h⟩

theorem early_veto_anchor_mono {C : Scales} {φ : ℤ →+ V} {W : Set V} {early : Finset ℤ}
    {k : ℤ} {O O' : Observation} (hPos : O.position = O'.position)
    (hAnchors : O.anchors ⊆ O'.anchors) (h : EarlyVeto C φ W early k O) :
    EarlyVeto C φ W early k O' := by
  obtain ⟨a, ha, anchor, hb, h⟩ := h
  exact ⟨a, ha, anchor, hAnchors hb, hPos ▸ h⟩

theorem decodes_reduce_anchors {C : Scales} {φ : ℤ →+ V} {W : Set V} {P : Positions ι}
    {indices : Finset ι} {early : Finset ℤ} {k : ℤ} {O O' : Observation} {i : ι}
    (hPos : O.position = O'.position) (hAnchors : O.anchors ⊆ O'.anchors)
    (hTrue : Retains C φ W P k O i) (hWide : Decodes C φ W P indices early k O' i) :
    Decodes C φ W P indices early k O i :=
  ⟨hWide.1, hTrue, fun _ hj ht => hWide.2.2.1 _ hj (retains_anchor_mono hPos hAnchors ht),
    fun hv => hWide.2.2.2 (early_veto_anchor_mono hPos hAnchors hv)⟩

end StarHeight.DeepFilter
