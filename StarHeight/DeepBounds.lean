module

public import StarHeight.DeepGrid

@[expose] public section

namespace StarHeight.DeepBounds

open OAI.GeneralizedStarHeight
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint
open DeepStop DeepTracking DeepActual DeepKeep

variable {α V : Type*} [AddCommGroup V]
variable {A : Parameters α V} {f v : ℤ → α} {s : ℤ}

theorem cut_positive_bounded (B : A.Bounds) {offset I : ℤ} {Δ : Set ℤ} {legal : (ℤ → α) → ℤ → Prop}
    {contact : Option ℤ} {middle : Bool}
    (H : DeepHead.Sender A f v legal Δ I s offset contact middle)
    (hMargin : 100 * A.scale.width ≤ A.scale.restartLength)
    (hP : 28 * A.scale.restartLength < 100 * offset)
    (hP' : 100 * offset < 30 * A.scale.restartLength) :
    0 < (DeepHead.data A f v s contact).base + offset - s ∧
      (DeepHead.data A f v s contact).base + offset - s < A.scale.restartLength := by
  have hc := sender_base_range B H
  have hp := B.width_pos A
  omega

theorem unmarked_endpoint_after {q base b : ℤ} (B : A.Bounds)
    (h : A.scale.unmarkedEnd base q = some b) : q < b := by
  have hπ := B.width_pos A
  dsimp only [Scale.unmarkedEnd] at h
  split at h
  · rename_i hLow
    have hL := lower_lt_two_before_upper B (q - base)
    have hr : 0 ≤ A.scale.roundState (q - base) := Int.emod_nonneg _ hπ.ne'
    have he := Option.some.inj h
    omega
  · split at h
    · have he := Option.some.inj h
      omega
    · simp at h

theorem unmarked_endpoint_bounded {q base b : ℤ} (B : A.Bounds)
    (h : A.scale.unmarkedEnd base q = some b) : b < base + A.scale.restartLength := by
  have hπ := B.width_pos A
  have hq := regular_distance_upper B h
  dsimp only [Scale.unmarkedEnd] at h
  split at h
  · have hr : A.scale.roundState (q - base) < A.scale.width := Int.emod_lt_of_pos _ hπ
    have he := Option.some.inj h
    omega
  · split at h
    · have he := Option.some.inj h
      omega
    · simp at h

/-- Every stopping case stays within the first two episodes after the cut. -/
theorem stop_distance_bound (B : A.Bounds) (P : Fields) {base e G offset b : ℤ}
    {next : ℤ → Prop} {o : Option ℤ} {ty : Kind}
    (hN : 11 * A.scale.width < A.scale.restartLength) (hOffset : 0 ≤ offset)
    (h : Stops A f P base G e next o ty b) :
    b - (base + offset) ≤ 2 * A.scale.restartLength + 4 * A.scale.width := by
  have hp := B.width_pos A
  cases h with
  | endOfWord he => omega
  | tail hRange _ =>
    unfold tailEnd
    split <;> omega
  | middle _ _ _ he =>
    have hb := unmarked_endpoint_bounded B he
    omega
  | absorb =>
    have hb := (A.length_bounds B f (base + A.scale.restartLength)).2
    omega
  | nextSender => omega

theorem stop_is_ahead (B : A.Bounds) (P : Fields) {base e G offset b : ℤ}
    {next : ℤ → Prop} {o : Option ℤ} {ty : Kind}
    (hOffset : offset < A.scale.restartLength)
    (hDisagreement : ∀ q, o = some q → base + offset ≤ q)
    (h : Stops A f P base G e next o ty b) : base + offset < b := by
  have hp := B.width_pos A
  cases h with
  | endOfWord he => omega
  | @tail q hRange _ =>
    have hq := hDisagreement q rfl
    unfold tailEnd
    split <;> omega
  | @middle q b _ _ _ he =>
    exact (hDisagreement q rfl).trans_lt (unmarked_endpoint_after B he)
  | @absorb q _ _ hInside _ _ =>
    exact (hDisagreement q rfl).trans_lt hInside
  | nextSender => omega

end StarHeight.DeepBounds
