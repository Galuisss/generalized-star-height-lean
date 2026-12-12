module

public import StarHeight.StatePath

/-! Window bounds and phase facts for passing from a physical deep
sender to the hypotheses of the transport calculation. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program
open OAI.GeneralizedStarHeight LocalMarkers WordIntervals
open EarlyState EpisodeTerminal EpisodeTerminal.Parameters DeepHead DeepStop DeepCross
open scoped Classical

variable {α W M X : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N h : ℕ}
  (P : Program α W M g K r d N)

structure PathSetup : Prop where
  inset : P.inset
  zero : 0 ∈ P.Δ
  small_offsets : ∀ p ∈ P.S.positions, 0 ≤ p
  size : 100*P.E.scale.width ≤ P.E.scale.restartLength
  short : ∀ t, P.E.center t ≤ t+35*P.E.scale.width
  periods : ∀ p : ℕ, 0 < p → p < P.E.searches.d → p*(Fintype.card M).factorial ∣ N
  turns : (Fintype.card M:ℤ)*P.E.searches.d+40*P.E.scale.width ≤ 28*P.E.scale.restartLength/100

namespace PathSetup
variable {P} {legal allow} {G D n : ℤ} {v f : ℤ → α} {a s : ℤ}
  (L : P.PathSetup) (H : P.FrontLaw legal allow G D n)

include L H

theorem windows (hG : G ≤ 40*P.E.scale.width) : P.GridWindows := by
  have hp := H.arithmetic.bounds.width_pos
  have hs := L.size
  refine ⟨L.size,?_,L.zero,?_,H.turns,?_⟩
  · intro δ hδ
    obtain ⟨p,hp',_⟩ := L.zero
    have := L.small_offsets _ hp'
    have := L.inset _ hp' _ hδ
    omega
  · intro t
    have := L.short t
    exact ⟨(H.arithmetic.center t).1,by omega⟩
  · intro f v t hper hn ha
    apply H.full f v t hper hn
    have := H.headBound
    exact fun i hi hi' => ha i hi (by omega)

omit L in
theorem pivot_standard {mid}
    (S : Sender P.E f v legal P.Δ P.I s a (P.contactOrigin f s) mid) :
    P.E.normalize v (P.pivot f v s) = P.pivot f v s := by
  have hv := (P.E.seed_spec.mp S.seed).1
  unfold pivot
  cases hc : P.contactOrigin f s with
  | none => exact H.normalized _ hv _
  | some t =>
    cases hm : P.E.η f t with
    | none =>
      rw [data_unmarked _ hm]
      exact H.normalized _ hv _
    | some m =>
      have hh := S.auxiliary_agrees t m hc hm
      rw [data_marked _ hm]
      change P.E.normalize v (P.E.marked f t m).base = (P.E.marked f t m).base
      rw [marked_base_eq_of_auxiliary _ hh]
      exact H.normalized _ hv _

theorem standard {mid} (hG : G ≤ 40*P.E.scale.width)
    (S : Sender P.E f v legal P.Δ P.I s a (P.contactOrigin f s) mid)
    (i : ℕ) (hi : 0 < i) (ha : AgreesOn f v (P.E.center s)
      (P.pivot f v s + (i:ℤ)*N + 40*P.E.scale.width)) :
    StandardHead P.E f v (P.pivot f v s+(i:ℤ)*N) := by
  have hv := (P.E.seed_spec.mp S.seed).1
  have hN : P.E.scale.restartLength = N := P.length
  have hnorm := H.increment (pivot_standard H S) hv i
  rw [hN] at hnorm
  have hs := L.size
  have hp := H.arithmetic.bounds.width_pos
  have hb := H.headBound
  have hl := L.short s
  have hbase : s-5*P.E.scale.width ≤ P.pivot f v s := (DeepTracking.sender_base_range H.arithmetic.bounds S).1
  have hlarge : (N:ℤ) ≤ (i:ℤ)*N := by exact_mod_cast Nat.le_mul_of_pos_left _ hi
  exact H.full f v _ hv hnorm (fun i hi hi' => ha i (by omega) (by omega))

theorem point {mid}
    (S : Sender P.E f v legal P.Δ P.I s a (P.contactOrigin f s) mid) :
    P.E.center s ≤ P.point f v s := by
  have hbase : s-5*P.E.scale.width ≤ P.pivot f v s := (DeepTracking.sender_base_range H.arithmetic.bounds S).1
  have := L.short s
  unfold Program.point
  omega

theorem insert {mid} (S : Sender P.E f v legal P.Δ P.I s a (P.contactOrigin f s) mid)
    (h₀ : 28*P.E.scale.restartLength < 100*a)
    (j : ℕ) (hAg : AgreesOn f v (P.E.center s) (P.pivot f v s+a+(j*N:ℕ))) :
    P.Insert f v (P.pivot f v s) (P.pivot f v s+a) j := by
  obtain ⟨p,hp,hd,hper⟩ := (P.E.seed_spec.mp S.seed).1
  have he := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hd.le)
    (by positivity : 0 ≤ (Fintype.card M:ℤ))
  have := L.turns
  exact ⟨⟨p,hp,hper,L.periods _ hp hd,by omega⟩,
    fun i hi hi' => hAg i ((L.point H S).trans hi) hi'⟩

end PathSetup
end StarHeight.EarlyPlan.Program
