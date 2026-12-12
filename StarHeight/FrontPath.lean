module

public import StarHeight.FrontVeto
public import StarHeight.DeepEarlyCross
public import StarHeight.Joint

/-! Tracking an early offset through padding. Small blocks keep the
original offset. The first large block normalizes once, after which the
receiver stays on the same legal rotation. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program

open OAI.GeneralizedStarHeight LocalMarkers WordIntervals
open EpisodeTerminal EpisodeTerminal.Parameters DeepTracking DeepCross DeepHead
open FrontVeto DeepStop DeepFilter DeepReceiver DeepEarlyCross
open scoped Classical Computability

variable {α W M : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N : ℕ}
  (P : Program α W M g K r d N)
  (legal : (ℤ → α) → ℤ → Prop) (allow : (ℤ → α) → ℤ → ℤ → Prop)
  (G D n : ℤ)

structure FrontLaw where
  arithmetic : Arithmetic P.E G D n P.E.normalizationBound
  small : P.SmallWindows
  span : 0 ≤ P.E.span
  short : G ≤ P.E.scale.stop
  room : 2*(P.E.adjustLength:ℤ) ≤ G
  covariant : ∀ v k, legal v k ↔ legal (fun i => v (i+k)) 0
  turns : ∀ v : ℤ → α, ShortPeriod P.E.searches.d v → Function.Periodic v (N:ℤ)
  next : ∀ v k, ShortPeriod P.E.searches.d v → legal v k → legal v (k+N)
  standard : ∀ v, ShortPeriod P.E.searches.d v → ∀ s, P.E.normalize v s = s →
    P.E.normalize v (s+N) = s+N
  normalized : ∀ v, ShortPeriod P.E.searches.d v → ∀ s, P.E.normalize v (P.E.normalize v s) = P.E.normalize v s
  offset : ∀ p ∈ P.S.positions, 0 < p ∧ p ≤ P.I
  ordinary : ∀ s, s+P.I ≤ P.E.center s
  head : ∀ f v s p, p ∈ P.S.positions → ShortPeriod P.E.searches.d v →
    legal v (s+p) → AgreesOn f v (s+p) (s+p+G) → Start P.E f v s
  headSize : ℤ
  headBound : headSize ≤ G
  full : ∀ f v s, ShortPeriod P.E.searches.d v → P.E.normalize v s = s →
    AgreesOn f v s (s+headSize) → StandardHead P.E f v s
  displaced : ∀ v s p, p ∈ P.S.positions → ShortPeriod P.E.searches.d v →
    ¬ShortPeriod d v → legal v (s+p) → headSize ≤ s-P.E.normalize v s
  after_span : ∀ v s p, p ∈ P.S.positions → ShortPeriod P.E.searches.d v →
    ¬ShortPeriod d v → legal v (s+p) → P.E.span < s-P.E.normalize v s
  head_end : ∀ s, P.E.center s ≤ s+headSize
  far : P.I + P.E.normalizationBound + P.E.adjustLength + P.E.span +
    P.E.normalizationBound < P.E.scale.stride
  early : P.E.scale.stride ≤ P.E.scale.restartLength - 25*P.E.scale.width
  rotation : ∀ v u k p q, p ∈ P.S.positions → ShortPeriod P.E.searches.d v →
    ShortPeriod P.E.searches.d u → legal v k → legal u k →
    MarkerSearch.FirstAfter {i | v i ≠ u i} k q →
    P.E.clock (q-k+p+P.E.adjustment v u-P.E.lag) ∉ P.E.badClock
  testLength : ℤ
  test_short : testLength ≤ P.E.adjustLength
  extra : ℤ
  adjust : ∀ f v q, 0 ≤ P.E.adjustedAnchor f v q - q ∧ P.E.adjustedAnchor f v q - q ≤ extra
  clock : ∀ p ∈ P.S.positions, ∀ a, 0 ≤ a → a ≤ testLength+extra →
    P.E.clock (p+a-P.E.lag) ∉ P.E.badClock
  rejection : ∀ f v k b, ShortPeriod P.E.searches.d v → ¬ShortPeriod d v →
    legal v k → AgreesOn f v k (k+testLength) → ¬allow f k b

variable {P legal allow G D n} {f v u : ℤ → α} {s t k l p z b e : ℤ}

structure Displaced (P : Program α W M g K r d N)
    (legal : (ℤ → α) → ℤ → Prop) (f v : ℤ → α) (p t k n : ℤ) : Prop where
  offset : p ∈ P.S.positions
  period : ShortPeriod P.E.searches.d v
  large : ¬ ShortPeriod d v
  phase : legal v k
  reach : P.run.Reach f t
  standard : StandardHead P.E f v t
  before : P.E.center t ≤ k
  lower : P.E.span < k-t
  moved : 0 ≤ k-p-t ∧ k-p-t ≤ P.E.normalizationBound
  clock : n ∣ k-p-t
  pure : AgreesOn f v (P.E.center t) k

namespace FrontLaw

variable (H : P.FrontLaw legal allow G D n)

include H

theorem large_match (ht : Displaced P legal f v p t k n) (hskip : SkippedAt P.E f t)
    (hu : ShortPeriod P.E.searches.d u) (hl : legal u k)
    (ha : AgreesOn f u k (k+2*(P.E.adjustLength:ℤ))) : u = v := by
  have hv := (H.offset _ ht.offset).2
  have hU := ht.moved.2
  have hf := H.far
  have he := H.early
  apply rotation_after_early_block H.arithmetic.bounds ht.standard hskip hu ht.before ht.pure ha
    H.span ht.lower (by omega) (by omega)
  intro q hq
  have hclock : P.E.clock (k-p-t) = 0 := by
    obtain ⟨a,he⟩ := ht.clock
    rw [he,mul_comm,← smul_eq_mul,map_zsmul,H.arithmetic.clock,smul_zero]
  have h := H.rotation v u k p q ht.offset ht.period hu ht.phase hl hq
  rw [show q-t+P.E.adjustment v u-P.E.lag =
    q-k+p+P.E.adjustment v u-P.E.lag+(k-p-t) by ring,map_add,hclock,add_zero]
  exact h

theorem rejects_early (ht : Displaced P legal f v p t k n) (hskip : SkippedAt P.E f t) :
    ¬allow f k b := by
  have hv := (H.offset _ ht.offset).2
  have hU := ht.moved.2
  have hclock : P.E.clock (k-p-t) = 0 := by
    obtain ⟨a,he⟩ := ht.clock
    rw [he,mul_comm,← smul_eq_mul,map_zsmul,H.arithmetic.clock,smul_zero]
  intro hallow
  apply H.rejection f v k b ht.period ht.large ht.phase _ hallow
  intro z hz hz'
  by_contra hne
  rcases MarkerSearch.search_some_or_none {i | f i ≠ v i} k z with hn | ⟨q,hq,hqz⟩
  · exact hn z hne hz le_rfl
  have hf : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center t) q := by
    refine ⟨hq.1,ht.before.trans hq.2.1,?_⟩
    intro j hj hj'
    rcases lt_or_ge j k with h|h
    · exact (hj (ht.pure j hj' h)).elim
    exact hq.2.2 j hj h
  have hlen := H.test_short
  have hfar := H.far
  have hqk := hq.2.1
  have hel := H.early
  have hlo := ht.lower
  apply standard_disagreement_excluded H.arithmetic.bounds ht.standard hskip hf H.span
    (by omega) (by omega) (by omega)
  have ha := H.adjust f v q
  have hbad := H.clock p ht.offset (P.E.adjustedAnchor f v q-k) (by omega) (by omega)
  rw [show P.E.adjustedAnchor f v q - (t+P.E.lag) =
      p+(P.E.adjustedAnchor f v q-k)-P.E.lag+(k-p-t) by ring,map_add,hclock,add_zero]
  exact hbad

theorem increment {z : ℤ} (hz : P.E.normalize v z = z)
    (hv : ShortPeriod P.E.searches.d v) (j : ℕ) :
    P.E.normalize v (z+(j:ℤ)*P.E.scale.restartLength) =
      z+(j:ℤ)*P.E.scale.restartLength := by
  rw [show P.E.scale.restartLength = N from P.length]
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
    exact H.standard _ hv _ ih

/-- Reach the displaced boundary at the end of a long periodic stretch. -/
theorem step_large {t : ℤ} (hs : P.run.Reach f s)
    (hp : p ∈ P.S.positions) (ht : P.E.normalize v s = t)
    (hSize : H.headSize ≤ s-t) (hSpan : P.E.span < s-t)
    (hv : ShortPeriod P.E.searches.d v) (hlarge : ¬ShortPeriod d v)
    (hphase : legal v (s+p)) (hstart : Start P.E f v s)
    (hbeg : AgreesOn f v (P.E.center s) (s+p))
    (hpure : AgreesOn f v (s+p) (s+p+N)) :
    Displaced P legal f v p (t+N) (s+p+N) n := by
  have hn := H.arithmetic.bounds.normalization v s
  rw [ht] at hn
  have hn' := H.arithmetic.normalize v s
  rw [ht] at hn'
  have hπ := H.arithmetic.bounds.width_pos
  have hN : P.E.scale.restartLength = N := P.length
  have hgap := H.arithmetic.length
  have hu := H.arithmetic.bounds.bound_le_width
  have hpos := (H.offset _ hp).1
  have hw := H.span
  have hreach : P.run.Reach f (t+N) := by
    have hh : AgreesOn f v (P.E.center s) (P.E.normalize v s + P.E.scale.stop) := by
      rw [ht]
      unfold EpisodeEndpoint.Scale.stop
      intro i hi hi'
      rcases lt_or_ge i (s+p) with h|h
      · exact hbeg i hi h
      exact hpure _ h (by omega)
    have hr := first_restart_of_horizons (hstart.sender H.arithmetic.bounds (H.arithmetic.center s).1) hh hh
    change _ ∧ (P.E.evaluate f s).ending = P.E.normalize v s + P.E.scale.restartLength at hr
    rw [ht,hN] at hr
    exact Boundaries.advance hs (.inl hr.1) hr.2 (by omega)
  have hnorm : P.E.normalize v t = t := ht ▸ H.normalized v hv s
  have hb := H.head_end (t+N)
  have hc := H.arithmetic.center (t+N)
  have hlow : s+p ≤ t+N := by
    have hbound := H.headBound
    have hh := (H.offset _ hp).2
    have hfit := H.short
    have h₁ := H.head_end s
    have h₂ := H.ordinary s
    unfold EpisodeEndpoint.Scale.stop at hfit
    omega
  exact ⟨hp,hv,hlarge,H.next _ _ hv hphase,hreach,
    H.full _ _ _ hv (H.standard _ hv t hnorm)
      (fun i hi hi' => hpure _ (by omega) (by omega)),by omega,by omega,
    ⟨by omega,by omega⟩,by
      rw [show s+p+N-p-(t+N) = -(t-s) by ring]
      exact dvd_neg.mpr hn',
    fun i hi hi' => hpure _ (by omega) hi'⟩

end FrontLaw
end StarHeight.EarlyPlan.Program
