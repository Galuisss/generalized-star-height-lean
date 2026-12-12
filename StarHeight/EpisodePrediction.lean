module

public import StarHeight.EpisodeOuterReads
public import StarHeight.ParamsNormalize
public import OAI.Computability.StarHeight.SuffixDecoder

@[expose] public section

namespace StarHeight
namespace EpisodeOuter

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers
open scoped Classical

variable {α M W : Type*} [Monoid M] [Fintype M] [AddCommGroup W] {g B : ℕ}

structure Prediction (M : Type*) (g : ℕ) where
  forward : M
  backward : M
  entries : Fin g → M

noncomputable def Plan.predictedFrom (A : Plan α M g B) (T : FreeMonoid α →* M)
    (E : EpisodeTerminal.Parameters α W) (v : Params.ShortStream α E.searches.d) (s : ℤ) : Prediction M g :=
  let r := s+A.earlyEnd
  let a := s-E.normalize v.val s
  let b := (-a) % (v.period * (Fintype.card M).factorial : ℕ)
  ⟨product T v.val r (r+b), product T v.val (r-a) r,
    (A.mainAnchors v.val s).elim (fun _ => 1)
      (fun p i => product T v.val (p i.castSucc) (p i.succ))⟩

/-- A short periodic prediction is read only in the window after the early intervals. -/
noncomputable def Plan.predict (A : Plan α M g B) (T : FreeMonoid α →* M)
    (E : EpisodeTerminal.Parameters α W) (f : ℤ → α) (s : ℤ) : Prediction M g :=
  if h : ∃ v : Params.ShortStream α E.searches.d,
      E.adjustmentSeed f (s+A.earlyEnd) = some v.val then
    A.predictedFrom T E h.choose s
  else ⟨1,1,fun _ => 1⟩

noncomputable def Plan.withPredictions (A : Plan α M g B) (T : FreeMonoid α →* M)
    (E : EpisodeTerminal.Parameters α W) : Plan α M g B :=
  { A with
    forward := fun f s => (A.predict T E f s).forward
    backward := fun f s => (A.predict T E f s).backward
    prediction := fun f s => (A.predict T E f s).entries }

theorem Plan.predict_congr (A : Plan α M g B) (T : FreeMonoid α →* M)
    (E : EpisodeTerminal.Parameters α W) {f f' : ℤ → α} {s : ℤ}
    (he : AgreesOn f f' (s+A.earlyEnd) (s+A.earlyEnd+E.adjustLength)) :
    A.predict T E f s = A.predict T E f' s := by
  have h := E.adjustmentSeed_congr he
  unfold Plan.predict
  rw [h]

omit [Fintype M] in
private theorem product_translate_period (T : FreeMonoid α →* M) {v : ℤ → α}
    {u z q : ℤ} (h : Function.Periodic v q) :
    product T v (u+q) (z+q) = product T v u z := by
  simp only [product, piece, show z+q-(u+q)=z-u by ring]
  apply congrArg T
  apply List.ofFn_inj.mpr
  funext i
  simpa only [add_right_comm] using h (u+i.val)

set_option maxHeartbeats 800000 in
/-- The virtual backward patch is neutralized by enough complete turns of the
periodic prefix, so the true linear part is retained. -/
theorem Plan.predict_absorbed (A : Plan α M g B) (T : FreeMonoid α →* M)
    (E : EpisodeTerminal.Parameters α W) (H : E.Bounds) (f : ℤ → α) (s d : ℤ)
    (hLen : Fintype.card M * E.searches.d ≤ E.adjustLength)
    (hBefore : s + A.earlyEnd + E.adjustLength ≤ d) :
    (A.predict T E f s).forward * (A.predict T E f s).backward *
      product T f (s+A.earlyEnd) d = product T f (s+A.earlyEnd) d := by
  let r := s+A.earlyEnd
  cases he : E.adjustmentSeed f r with
  | none =>
    have hn : E.adjustmentSeed f (s+A.earlyEnd) = none := he
    simp [Plan.predict, hn]
  | some v =>
    let w : Params.ShortStream α E.searches.d := ⟨v, (E.adjustmentSeed_spec.mp he).1⟩
    let p := w.period
    let m := Fintype.card M
    let a := s - E.normalize v s
    let b := (-a) % (p * m.factorial : ℕ)
    let L : ℤ := (p * m.factorial : ℕ)
    have hl : 0 < L := by
      change 0 < ((p * m.factorial : ℕ) : ℤ)
      exact_mod_cast Nat.mul_pos w.period_pos (Nat.factorial_pos m)
    have ha : 0 ≤ a := sub_nonneg.mpr (H.normalization v s).2
    have hb : 0 ≤ b := Int.emod_nonneg _ hl.ne'
    have hdiv : L ∣ a+b := by
      refine ⟨-((-a)/L),?_⟩
      have hh := Int.emod_add_mul_ediv (-a) L
      change a + (-a) % L = _
      linarith
    obtain ⟨q,hq⟩ := hdiv
    have hq₀ : 0 ≤ q := by
      by_contra! h
      have hh := mul_neg_of_pos_of_neg hl h
      omega
    let q' := q.toNat
    have hqZ : (q' : ℤ) = q := Int.toNat_of_nonneg hq₀
    have hhLen : a+b = (((q' * m.factorial) * p : ℕ) : ℤ) := by
      rw [hq]
      push_cast
      rw [hqZ]
      dsimp only [L]
      push_cast
      ring
    have hperiod : Function.Periodic v (a+b) := by
      rw [hhLen]
      push_cast
      exact w.periodic.nat_mul (q' * m.factorial)
    have hBlock : product T v (r-a) r = product T v (r+b) (r+b+a) := by
      have hh := product_translate_period T (u := r-a) (z := r) hperiod
      rw [show r-a+(a+b)=r+b by ring, show r+(a+b)=r+b+a by ring] at hh
      exact hh.symm
    let c := T (segment v r p)
    have hAB : product T v r (r+b) * product T v (r-a) r =
        c^(q' * m.factorial) := by
      rw [hBlock, ← product_append T v (by omega) (by omega)]
      have hd : r+b+a-r = (((q'*m.factorial)*p : ℕ) : ℤ) := by omega
      simp only [product, piece, hd, Int.toNat_natCast, c]
      exact PeriodicCuts.product_periods T w.periodic r _
    let z := r + (m*p : ℕ)
    have hpLen : (m*p : ℕ) ≤ E.adjustLength :=
      (Nat.mul_le_mul_left m w.period_lt.le).trans hLen
    have hz : z ≤ r + E.adjustLength := by
      dsimp only [z]
      have hk : (((m*p : ℕ) : ℤ)) ≤ E.adjustLength := by exact_mod_cast hpLen
      omega
    have hzd : z ≤ d := hz.trans hBefore
    have hrz : r ≤ z := le_add_of_nonneg_right (by positivity)
    have hv := (E.adjustmentSeed_spec.mp he).2
    have hF : product T f r z = c^m := by
      rw [product_congr T hrz (fun i hi hi' => hv i hi (hi'.trans_le hz))]
      have heq : z-r=(m*p : ℕ) := by dsimp only [z]; ring
      simp only [product, piece, heq, Int.toNat_natCast, c]
      exact PeriodicCuts.product_periods T w.periodic r m
    have hprod : product T f r d = c^m * product T f z d := by
      rw [product_append T f hrz hzd,hF]
    have hp : A.predict T E f s = A.predictedFrom T E w s := by
      have hex : ∃ u : Params.ShortStream α E.searches.d,
          E.adjustmentSeed f (s+A.earlyEnd) = some u.val := ⟨w,he⟩
      have heq : hex.choose = w := Subtype.ext (Option.some.inj (hex.choose_spec.symm.trans he))
      rw [Plan.predict, dite_eq_left hex, heq]
    rw [hp]
    change product T v r (r+b) * product T v (r-a) r * product T f r d = _
    rw [hAB,hprod]
    exact absorption_of_full_turns c (product T f z d) q'

end EpisodeOuter
end StarHeight
