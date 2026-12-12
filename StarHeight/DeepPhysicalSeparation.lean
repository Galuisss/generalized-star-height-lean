module

public import StarHeight.Joint
public import StarHeight.DeepLanguagePieces
public import StarHeight.DeepMatching

@[expose] public section

namespace StarHeight.DeepPhysicalSeparation

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers
open EpisodeTerminal EpisodeTerminal.Parameters EarlyPlan EarlyState DeepHead DeepFilter DeepStop DeepCross
open DeepTracking DeepExclusion DeepLanguage DeepFromDeep
open scoped Computability

variable {α W M ι : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N : ℕ}
variable (P : Program α W M g K r d N)
variable (E : Tests α W ι (Space M × Memory M g K r) (Space M))
variable {f : ℤ → α} {e : ℤ}

/-- Local phase facts needed at the initial cut and at actual restart
origins reached by matching padding. -/
structure MatchPlan (A : Parameters α W) (f v : ℤ → α) (s k offset G base : ℤ)
    (legal : (ℤ → α) → ℤ → Prop) : Prop where
  center : A.center s ≤ k
  head_room : A.center s - s ≤ offset
  offset_room : G ≤ offset
  standard : ∀ j : ℕ, 0 < j →
    AgreesOn f v (A.center s) (base + (j : ℤ) * A.scale.restartLength + G) →
    StandardHead A f v (base + (j : ℤ) * A.scale.restartLength)
  first : ∀ q u, MarkerSearch.FirstAfter {x | f x ≠ v x} (A.center s) q →
    SkippedAt A f s → ShortPeriod A.searches.d u → legal u k →
    AgreesOn f u k (k + 2 * (A.adjustLength : ℤ)) → u = v
  later : ∀ (j : ℕ) q u, 0 < j →
    let t := base + (j : ℤ) * A.scale.restartLength
    MarkerSearch.FirstAfter {x | f x ≠ v x} (A.center t) q →
    SkippedAt A f t → StandardHead A f v t →
    ShortPeriod A.searches.d u → legal u (t + offset) →
    AgreesOn f v (A.center t) (t + offset) →
    AgreesOn f u (t + offset) (t + offset + 2 * (A.adjustLength : ℤ)) → u = v

/-- Recover the true periodic continuation from an arbitrary deep sending
word and its following physical padding word. -/
theorem padded_sender (C : E.Covariant) (L : E.Local)
    {s k l : ℤ} {j : EarlyPlan.Join α M g K r}
    (hA : E.terminal = P.E) (hN : E.terminal.scale.restartLength = E.padLength)
    (hG : 0 ≤ E.scales.G) (hFit : 2 * (E.terminal.adjustLength : ℤ) ≤ E.padLength)
    (hCov : ∀ u : ℤ → α, ∀ t, E.legal u t ↔ E.legal (fun i => u (i + t)) 0)
    (hs : P.run.Reach f s) (hEnd : P.run.Reach f e) (hse : s < e)
    (hsk : s ≤ k) (hkl : k ≤ l) (hle : l ≤ e) (hp : piece f s k ∈ E.send j)
    (hPad : E.Padding f k l)
    (hPlan : ∀ v i, E.SendAt f v s k j.1 i →
      MatchPlan E.terminal f v s k ((E.positions v).offset i) E.scales.G
        (data E.terminal f v s (E.contact f s)).base E.legal) :
    ∃ (v : ℤ → α) (i : ι) (n : ℕ), E.SendAt f v s k j.1 i ∧ l = k + (n : ℤ) * E.terminal.scale.restartLength ∧
      AgreesOn f v (E.terminal.center s) l := by
  obtain ⟨v, i, hSend⟩ := E.send_at_of_mem C L hp (DeepLanguage.Tests.realizes_interval f hsk)
  have hk : s + (piece f s k).length = k := by have := length_piece (f := f) hsk; omega
  rw [hk] at hSend
  have H := hPlan v i hSend
  change Boundaries P.E f 0 s at hs
  change Boundaries P.E f 0 e at hEnd
  obtain ⟨n, hLen, hAgree⟩ := DeepMatching.matching_padding L.bounds hSend.2.2.2.1
    (hA.symm ▸ P.long) (hA.symm ▸ hs) (hA.symm ▸ hEnd) hse hkl hle
    hSend.2.1 H.center H.head_room hG H.offset_room hN hFit hCov hPad
    H.standard H.first H.later
  exact ⟨v, i, n, hSend, hLen, hAgree⟩

theorem from_deep (C : E.Covariant) (L : E.Local) {J : Finset ι} {T : Positions ι}
    {one : (ℤ → α) → ℤ → Prop} {M₀ : ℕ} {preliminary D : ℤ}
    (hA : E.terminal = P.E) (hN : E.terminal.scale.restartLength = E.padLength)
    (hG : 0 ≤ E.scales.G) (hFit : 2 * (E.terminal.adjustLength : ℤ) ≤ E.padLength)
    (hCov : ∀ u : ℤ → α, ∀ t, E.legal u t ↔ E.legal (fun i => u (i + t)) 0)
    (hM : d ^ 2 ≤ M₀) (hEnd : P.run.Reach f e)
    (hPlan : ∀ s k j v i, E.SendAt f v s k j i →
      MatchPlan E.terminal f v s k ((E.positions v).offset i) E.scales.G
        (data E.terminal f v s (E.contact f s)).base E.legal)
    (hLegal : ∀ v k, ShortPeriod E.terminal.searches.d v → E.legal v k →
      ∀ n : ℕ, E.legal v (k + (n : ℤ) * E.terminal.scale.restartLength))
    (hClass : ∀ l v, E.legal v l → ShortPeriod d v ∨
      (AgreesOn f v l (l + (M₀ : ℤ)) → one f l))
    (hReject : ∀ s k l j v i (n : ℕ) q, P.run.Reach f s → s < e →
      E.SendAt f v s k j i → l = k + (n : ℤ) * E.terminal.scale.restartLength →
      AgreesOn f v (E.terminal.center s) l →
      MarkerSearch.FirstAfter {x | f x ≠ v x} (E.terminal.center s) q → q < e →
      l + M₀ ≤ q ∧ (ShortPeriod d v → VetoReason E.terminal J T D f v l q)) :
    ∀ s k l b j y, P.run.Reach f s → s ≤ k → k ≤ l → l ≤ b → b ≤ e →
      piece f s k ∈ E.transmission.send j → piece f k l ∈ E.transmission.padding∗ →
      piece f l b ∈ P.receive (allow E.terminal J T one d M₀ preliminary D) y → False := by
  intro s k l b j y hs hsk hkl hlb hbe hSend hPad hReceive
  have hpos := (E.send_length hSend).1
  have hlen := length_piece (f := f) hsk
  have hse : s < e := by omega
  obtain ⟨v, i, n, hS, hLen, hPrefix⟩ := padded_sender P E C L hA hN hG hFit hCov hs hEnd hse
    hsk hkl (hlb.trans hbe) hSend hPad (hPlan s k j.1)
  have H := hPlan s k j.1 v i hS
  have S := hS.2.2.2.1
  have hPhase := hLegal v k (E.terminal.seed_spec.mp S.seed).1
    (by rw [hS.2.1]; exact S.legal_cut) n
  rw [← hLen] at hPhase
  have hCenter := H.center.trans hkl
  have hAccept := (P.receiver_at (allow E.terminal J T one d M₀ preliminary D) hlb hReceive).1
  have hFits : l + (M₀ : ℤ) ≤ b := by
    have h₁ := hAccept.1
    have h₂ := le_max_left (M₀ : ℤ) preliminary
    omega
  have hType : ShortPeriod d v ∨
      (E.legal v l → AgreesOn f v l (l + (M₀ : ℤ)) → one f l) :=
    (hClass l v hPhase).imp_right (fun h _ => h)
  cases hq : mismatch f v (E.terminal.center s) e with
  | none =>
    have hPure := first_mismatch_before hq
    have h₁ : AgreesOn f v l (l + (M₀ : ℤ)) := fun x hx hx' =>
      hPure x (hCenter.trans hx) (hx'.trans_le (hFits.trans hbe))
    have h₂ : AgreesOn f v l b := fun x hx hx' =>
      hPure x (hCenter.trans hx) (hx'.trans_le hbe)
    exact DeepFromDeep.early_rejected_after_matching hM hPhase hType h₁ (.inl h₂) hAccept.2
  | some q =>
    obtain ⟨hq₀, hqEnd⟩ := mismatch_found hq
    obtain ⟨hAfter, hReason⟩ := hReject s k l j.1 v i n q hs hse hS hLen hPrefix hq₀ hqEnd
    have hFirst := DeepJoin.firstAfter_cut hq₀ hCenter hPrefix
    have h₁ : AgreesOn f v l (l + (M₀ : ℤ)) := fun x hx hx' =>
      agrees_before_first hFirst x hx (hx'.trans_le hAfter)
    rcases hClass l v hPhase with hSmall | hLarge
    · exact DeepFromDeep.early_rejected_after_matching hM hPhase (.inl hSmall) h₁
        (.inr ⟨q, hFirst, hReason hSmall⟩) hAccept.2
    · exact early_large_rejected (hLarge h₁) hAccept.2

end StarHeight.DeepPhysicalSeparation
