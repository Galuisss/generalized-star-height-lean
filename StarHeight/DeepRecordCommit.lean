module

public import StarHeight.CommitState
public import StarHeight.DeepRecordPayload

@[expose] public section

namespace StarHeight.EarlyPlan.Program.Path

open OAI.GeneralizedStarHeight LocalMarkers WordIntervals
open EpisodeTerminal EpisodeTerminal.Parameters DeepHead DeepStop DeepCross DeepTracking EarlyState
open scoped Classical

variable {α W M X : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N h : ℕ}
  {P : Program α W M g K r d N} {B : Mail α W M X g K r d N h P}
  {m : Message M X g K r h} {f v : ℤ → α} {s a e t k b δ : ℤ} {x : Space M}
  (R : P.Path B m f v s a e x)
include R

set_option maxHeartbeats 1200000 in
/-- Evaluate the transmitted record on the actual grid. At an absorption
the intermediate result is used by the absorbed episode's state update. -/
theorem record_post {j : ℕ}
    (ht : t = P.pivot f v s+(j:ℤ)*N) (hk : k = P.pivot f v s+a+(j:ℤ)*N)
    (hpre : AgreesOn f v (P.E.center s) k)
    (hshift : m.row ≠ .marked → δ = P.pivot f v s - P.E.normalize v s)
    (hδ : δ ≤ P.E.scale.width)
    {G available : ℤ} {next : ℤ → Prop} {kind : Kind}
    (hG : 0 ≤ G) (hGmax : G ≤ P.E.scale.restartLength) (hOffset : 0 ≤ a)
    (hCenter : P.E.center s - s ≤ G) (hCenter' : s ≤ P.E.center s)
    (hEarly : ∀ u (i : Slot M g K r), u + P.layout.position i ≤ P.E.center u)
    (hstop : Stops P.E f ⟨m.row,m.middle,δ⟩ t G available next
      (mismatch f v k available) kind b)
    (hSeen : AgreesOn f v k (k+G))
    (hCenterCut : P.E.center s ≤ k)
    (hStandard : ∀ j : ℕ, 0 < j →
      AgreesOn f v (P.E.center s) (P.pivot f v s + (j : ℤ)*N+G) →
      StandardHead P.E f v (P.pivot f v s + (j : ℤ)*N))
    (hSmallBase : ShortPeriod d v →
      P.deepSlots f v s (P.pivot f v s+a) ≠ ∅ → P.pivot f v s = s)
    (hSeed : P.pivot f v s+a+(P.E.searches.d : ℤ)^2 ≤ P.pivot f v s+N)
    (hActualSlot : let u := if j=0 then s else t
      u+P.I ≤ k ∧ k + (P.E.searches.d : ℤ)^2 ≤ u+N)
    (hEarlyPred : s+P.I ≤ P.pivot f v s+a)
    (hLeft : (P.E.searches.d : ℤ)^2 ≤ P.pivot f v s+a-P.E.center s)
    (hRight : (P.E.searches.d : ℤ)^2 ≤ s+N-(P.pivot f v s+a))
    (hWindow : (P.E.searches.d : ℤ)^2 ≤ N-P.I)
    (hMargin : P.E.center s ≤ P.pivot f v s+a-Fintype.card M*(d : ℤ) ∧
      s+P.I ≤ P.pivot f v s+a-Fintype.card M*(d : ℤ)) :
    ((kind = .absorb ∨ kind = .nextSender) →
      P.moveRecord m f v k (t+N) = P.run.record f (t+N)) ∧
    (kind ≠ .noDisagreement → P.recordOut m f v k b kind = P.run.record f b) := by
  let base := P.pivot f v s
  let k₀ := base+a
  have hN : P.E.scale.restartLength = N := P.length
  have hk₀ : k = k₀ + (j : ℤ)*P.E.scale.restartLength := by rw [hN]; exact hk
  have hMem : m.record = P.deepRecord f v s k₀ (P.run.record f s) := R.dispatch.2.2.1
  have hSh := R.shift_size
  let bounds : P.E.Bounds := P.geometry.bounds
  have hPi := bounds.width_pos P.E
  have hLong : 11*P.E.scale.width < P.E.scale.restartLength := P.long
  have hP := bounds.bound_nonneg
  cases hm : mismatch f v k available with
  | none =>
    have hKind : kind = .noDisagreement := by
      have hh := hstop
      rw [hm] at hh
      cases hh
      rfl
    subst kind
    exact ⟨by simp,by simp⟩
  | some q =>
    have hK := (mismatch_found hm).1
    have hRoom : k+G ≤ q := by
      by_contra! he
      exact hK.1 (hSeen q hK.2.1 he)
    have hFirst : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q := by
      refine ⟨hK.1,hCenterCut.trans hK.2.1,?_⟩
      intro i hi hi'
      rcases lt_or_ge i k with h|h
      · exact (hi (hpre i hi' h)).elim
      · exact hK.2.2 i hi h
    have hStd (i : ℕ) (hi : 0 < i)
        (he : base+(i : ℤ)*P.E.scale.restartLength+G ≤ q) :
        StandardHead P.E f v (base+(i : ℤ)*P.E.scale.restartLength) := by
      rw [hN] at he ⊢
      exact hStandard i hi (fun z hz hz' => agrees_before_first hFirst z hz (hz'.trans_le he))
    have hStop : Stops P.E f ⟨m.row,m.middle,δ⟩ (base+(j : ℤ)*P.E.scale.restartLength)
        G available next (some q) kind b := by
      rw [hN,← ht]
      rwa [hm] at hstop
    have hRoom' : base+(j : ℤ)*P.E.scale.restartLength+a+G ≤ q := by omega
    have hBaseCenter : P.E.center s ≤ k₀ := by
      have hM : 0 ≤ (Fintype.card M : ℤ)*d := by positivity
      have h := hMargin.1
      dsimp only [k₀, base]
      omega
    have hMove (hKind : kind = .absorb ∨ kind = .nextSender) :
        P.moveRecord m f v k (t+N) = P.run.record f (t+N) := by
      have hpivot : t+N = base+((j+1 : ℕ) : ℤ)*P.E.scale.restartLength := by
        rw [hN,ht]
        push_cast
        ring
      rw [hk₀,hpivot]
      have hSeed' : k₀+(P.E.searches.d : ℤ)^2 ≤ base+P.E.scale.restartLength := by
        rw [hN]
        exact hSeed
      have hActualSlot' : let z := if j=0 then s else base+(j:ℤ)*P.E.scale.restartLength
          z+P.I ≤ k₀+(j:ℤ)*P.E.scale.restartLength ∧
          k₀+(j:ℤ)*P.E.scale.restartLength+(P.E.searches.d : ℤ)^2 ≤ z+N := by
        rw [← hk₀, hN, ← ht]
        exact hActualSlot
      by_cases hSmall : ShortPeriod d v
      · by_cases hEmpty : P.deepSlots f v s k₀ = ∅
        · exact P.moveRecord_of_overrun_empty_small R.sender m hMem hGmax R.start hFirst hStd
            j _ hStop hKind R.small.small hSmall hEmpty
            hBaseCenter hEarlyPred hRight hSeed'
        · exact P.moveRecord_of_overrun_small R.sender (hSmallBase hSmall hEmpty) m hMem hGmax
            R.start hFirst hStd j _ hStop hKind R.small.small hSmall hCenter' hLeft hRight hWindow hMargin
      · exact P.moveRecord_of_overrun_large R.sender m hMem hGmax R.start hFirst hStd j _ hStop hKind
          R.small.small hSmall hBaseCenter hSeed' hActualSlot'
    refine ⟨hMove,?_⟩
    intro _
    by_cases hNext : kind = .nextSender
    · have hb : b = t+N := by
        subst kind
        rw [hm] at hstop
        cases hstop
        rw [hN]
      rw [recordOut,ite_eq_left hNext,hb]
      exact hMove (.inr hNext)
    · exact P.record_out_consumed R.small R.sender m hG hGmax hOffset R.start hFirst hCenter
        hStd _ rfl hshift hδ hSh.2 j hRoom' hStop hNext hEarly

end StarHeight.EarlyPlan.Program.Path
