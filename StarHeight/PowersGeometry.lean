module

public import OAI.Computability.StarHeight.CanonicalEpisodes
public import OAI.Computability.StarHeight.PeriodicLanguages
public import StarHeight.Basic

@[expose] public section

namespace StarHeight.Powers

open OAI.GeneralizedStarHeight
open WordIntervals PeriodicTemplates
open scoped Computability

variable {α : Type*}

/-- Nonempty primitive representatives of the bi-infinite repetitions. -/
def Primitive (c : List α) : Prop :=
  0 < c.length ∧ ∀ v k, c = wordPower v k → k ≤ 1

/-- Two words differ by moving an initial factor to the end. -/
def CyclicShifts (c d : List α) : Prop :=
  ∃ u v : List α, c = u ++ v ∧ d = v ++ u

/-- A repetition aligned at position `s`. -/
noncomputable def repetition (c : List α) (hc : 0 < c.length) (s : ℤ) : ℤ → α :=
  LocalMarkers.continuation (fun i : Fin c.length => c.get i) s c.length hc le_rfl

theorem repetition_periodic (c : List α) (hc : 0 < c.length) (s : ℤ) :
    Function.Periodic (repetition c hc s) (c.length : ℤ) :=
  LocalMarkers.continuation_periodic _ _ _ _ _

theorem repetition_realizes (c : List α) (hc : 0 < c.length) (s : ℤ) :
    Realizes c s (repetition c hc s) := by
  intro i
  have hperiod : LocalMarkers.Period (fun j : Fin c.length => c.get j) c.length := by
    intro j k h
    have hj := j.isLt
    have hk := k.isLt
    omega
  exact LocalMarkers.continuation_agrees s hc le_rfl hperiod i

theorem segment_wordPower_of_periodic (f : ℤ → α) (s : ℤ) (p k : ℕ)
    (hp : Function.Periodic f (p : ℤ)) :
    segment f s (p * k) = wordPower (segment f s p) k := by
  induction k with
  | zero => simp [WordIntervals.segment]
  | succ k ih =>
    rw [Nat.mul_succ, segment_add, ih, wordPower_add, wordPower_one]
    congr 1
    apply List.ofFn_inj.mpr
    funext i
    have he : s + ((p * k : ℕ) : ℤ) + i.val = s + (i.val : ℤ) + (k : ℤ) * p := by
      push_cast
      ring
    rw [he]
    exact hp.int_mul (k : ℤ) (s + i.val)

theorem repetition_wordPower (c : List α) (hc : 0 < c.length) (s : ℤ) (k : ℕ) :
    segment (repetition c hc s) s (c.length * k) = wordPower c k := by
  rw [segment_wordPower_of_periodic _ _ _ _ (repetition_periodic c hc s),
      realizes_iff_segment.mp (repetition_realizes c hc s)]

theorem Primitive.dvd_period {c : List α} (hc : Primitive c) (s r : ℤ)
    (h : Function.Periodic (repetition c hc.1 s) r) :
    (c.length : ℤ) ∣ r := by
  let p := c.length
  let f := repetition c hc.1 s
  have hreg : Function.Periodic f (p : ℤ) := repetition_periodic c hc.1 s
  let g := Int.gcd (p : ℤ) r
  have hg : 0 < g := Int.gcd_pos_of_ne_zero_left r (by have := hc.1; dsimp [p]; omega)
  have hgd : g ∣ p := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (p : ℤ) r)
  have hper : Function.Periodic f (g : ℤ) := by
    dsimp only [g]
    rw [Int.gcd_eq_gcd_ab]
    simpa [mul_comm] using
      (hreg.int_mul (Int.gcdA (p : ℤ) r)).add_period (h.int_mul (Int.gcdB (p : ℤ) r))
  obtain ⟨k, hk⟩ := hgd
  have hword : c = wordPower (segment f s g) k := by
    rw [← segment_wordPower_of_periodic _ _ _ _ hper, ← hk]
    exact (realizes_iff_segment.mp (repetition_realizes c hc.1 s)).symm
  have hk' := hc.2 _ _ hword
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp only [Nat.mul_zero] at hk
    exact (Nat.ne_of_gt hc.1) hk
  have he : k = 1 := by omega
  rw [he, Nat.mul_one] at hk
  change (p : ℤ) ∣ r
  rw [hk]
  exact Int.gcd_dvd_right (p : ℤ) r

theorem repetition_shift_iff {c : List α} (hc : Primitive c) (s t : ℤ) :
    repetition c hc.1 s = repetition c hc.1 t ↔ (c.length : ℤ) ∣ (t - s) := by
  let f := repetition c hc.1 s
  have hshift : ∀ x, repetition c hc.1 t x = f (x - (t - s)) := by
    intro x
    unfold f repetition LocalMarkers.continuation
    congr 2
    rw [show x - (t - s) - s = x - t by omega]
  constructor
  · intro h
    apply hc.dvd_period s (t - s)
    intro x
    change f (x + (t - s)) = f x
    have he : f (x + (t - s)) = repetition c hc.1 t (x + (t - s)) := congrFun h _
    rw [he, hshift, add_sub_cancel_right]
  · rintro ⟨k, hk⟩
    funext x
    change f x = repetition c hc.1 t x
    rw [hshift, hk, mul_comm]
    exact ((repetition_periodic c hc.1 s).sub_int_mul_eq (x := x) k).symm

theorem repetition_eq_cyclicShifts {c d : List α}
    (hc : Primitive c) (hd : Primitive d) (s t : ℤ)
    (h : repetition c hc.1 s = repetition d hd.1 t) : CyclicShifts c d := by
  let f := repetition c hc.1 s
  have hp : Function.Periodic f (c.length : ℤ) := repetition_periodic c hc.1 s
  have hpd := repetition_periodic d hd.1 t
  rw [← h] at hpd
  have hpc := hp
  change Function.Periodic (repetition c hc.1 s) _ at hpc
  rw [h] at hpc
  have hcd := Int.natCast_dvd_natCast.mp (hc.dvd_period s (d.length : ℤ) hpd)
  have hdc := Int.natCast_dvd_natCast.mp (hd.dvd_period t (c.length : ℤ) hpc)
  have hlen := Nat.dvd_antisymm hcd hdc
  let k := ((t - s) % (c.length : ℤ)).toNat
  have hk0 : 0 ≤ (t - s) % (c.length : ℤ) := Int.emod_nonneg _ (by have := hc.1; omega)
  have hk1 := Int.emod_lt_of_pos (t - s) (show 0 < (c.length : ℤ) by exact_mod_cast hc.1)
  have hkcast : (k : ℤ) = (t - s) % (c.length : ℤ) := Int.toNat_of_nonneg hk0
  have hklen : k ≤ c.length := by omega
  have hfun x : f (t + x) = f (s + k + x) := by
    have hmod := Int.emod_add_mul_ediv (t - s) (c.length : ℤ)
    have harg : t + x = s + k + x + ((t - s) / (c.length : ℤ)) * c.length := by
      rw [hkcast, mul_comm ((t - s) / (c.length : ℤ))]
      omega
    rw [harg]
    exact hp.int_mul ((t - s) / (c.length : ℤ)) (s + k + x)
  refine ⟨segment f s k, segment f (s + k) (c.length - k), ?_, ?_⟩
  · rw [← segment_add, Nat.add_sub_of_le hklen]
    exact (realizes_iff_segment.mp (repetition_realizes c hc.1 s)).symm
  · have he : segment f t d.length = d := by
      change segment (repetition c hc.1 s) t d.length = d
      rw [h]
      exact realizes_iff_segment.mp (repetition_realizes d hd.1 t)
    rw [← he, ← hlen]
    have ht : segment f t c.length = segment f (s + k) c.length := by
      apply List.ofFn_inj.mpr
      funext i
      exact hfun i.val
    rw [ht]
    calc
      segment f (s + k) c.length =
          segment f (s + k) ((c.length - k) + k) := by rw [Nat.sub_add_cancel hklen]
      _ = segment f (s + k) (c.length - k) ++
          segment f (s + k + ((c.length - k : ℕ) : ℤ)) k := segment_add _ _ _ _
      _ = _ := by
        congr 1
        have hcenter : s + (k : ℤ) + ((c.length - k : ℕ) : ℤ) = s + c.length := by omega
        rw [hcenter]
        apply List.ofFn_inj.mpr
        funext i
        have harg : s + c.length + (i.val : ℤ) = s + (i.val : ℤ) + c.length := by omega
        rw [harg]
        exact hp _

/-- Distinct continuations with periods bounded by `p` cannot agree on `p²` letters. -/
theorem repetition_eq_of_agrees {c d : List α} (hc : 0 < c.length) (hd : 0 < d.length)
    {p : ℕ} (hc' : c.length ≤ p) (hd' : d.length ≤ p) (s t a : ℤ)
    (h : LocalMarkers.AgreesOn (repetition c hc s) (repetition d hd t) a (a + (p : ℤ) * p)) :
    repetition c hc s = repetition d hd t := by
  apply LocalMarkers.periodic_agree (by exact_mod_cast hc) (by exact_mod_cast hd)
    (repetition_periodic c hc s) (repetition_periodic d hd t) a
  intro i hi hi'
  have hprod : (c.length : ℤ) * d.length ≤ (p : ℤ) * p := by
    exact_mod_cast Nat.mul_le_mul hc' hd'
  exact h i hi (by omega)

/-- The length of an aligned whole-power factor. -/
theorem length_wordPower (c : List α) (k : ℕ) :
    (wordPower c k).length = c.length * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, wordPower_add, List.length_append, ih, wordPower_one]

/-- A factor of one of the listed two-sided repetitions. -/
def PeriodicInterval (C : Set (List α)) (u : List α) : Prop :=
  ∃ c ∈ C, ∃ hc : 0 < c.length, ∃ s : ℤ,
    u = segment (repetition c hc 0) s u.length

/-- Every factor of the specified window length contains a long periodic interval. -/
def Recurrent (C : Set (List α)) (L B : ℕ) : Language α :=
  { w | ∀ v : List α, v <:+: w → v.length = B →
    ∃ u : List α, u <:+: v ∧ u.length = L ∧ PeriodicInterval C u }

theorem recurrent_height_zero [Finite α] (C : Set (List α)) (L B : ℕ) :
    AtMost 0 (Recurrent C L B) := by
  classical
  let bad : Language α := { v | v.length = B ∧
    ¬ ∃ u : List α, u <:+: v ∧ u.length = L ∧ PeriodicInterval C u }
  have hbad : AtMost 0 bad :=
    AtMost.finite ((List.finite_length_eq α B).subset fun _ h => h.1)
  let all : Language α := (0 : Language α)ᶜ
  have hall : AtMost 0 all := AtMost.zero.compl
  have he : Recurrent C L B = (all * bad * all)ᶜ := by
    ext w
    change (∀ v : List α, v <:+: w → v.length = B →
      ∃ u : List α, u <:+: v ∧ u.length = L ∧ PeriodicInterval C u) ↔ ¬ w ∈ all * bad * all
    simp only [Language.mem_mul]
    constructor
    · intro h
      rintro ⟨_, ⟨a, _, v, hv, rfl⟩, b, _, rfl⟩
      exact hv.2 (h _ ⟨a, b, by simp [List.append_assoc]⟩ hv.1)
    · intro h v hv hvB
      by_contra hu
      obtain ⟨a, b, rfl⟩ := hv
      exact h ⟨a ++ v, ⟨a, Language.notMem_zero a, v, ⟨hvB, hu⟩, rfl⟩,
        b, Language.notMem_zero b, by simp [List.append_assoc]⟩
  rw [he]
  exact ((hall.mul hbad).mul hall).compl

theorem exists_factor_length {w : List α} {B : ℕ} (hB : B ≤ w.length) :
    ∃ v : List α, v <:+: w ∧ v.length = B := by
  refine ⟨w.take B, ⟨[], w.drop B, by simp⟩, ?_⟩
  simp [List.length_take, min_eq_left hB]

theorem recurrent_empty_fiber [Finite α] {M : Type*} [Monoid M]
    (T : FreeMonoid α →* M) (a : M) (L B : ℕ) :
    AtMost 0 ({w | T (FreeMonoid.ofList w) = a ∧ w ∈ Recurrent ∅ L B} : Language α) := by
  apply AtMost.finite ((List.finite_length_lt α B).subset ?_)
  intro w hw
  by_contra h
  obtain ⟨v, hv, hlen⟩ := exists_factor_length (Nat.le_of_not_gt h)
  obtain ⟨u, _, _, c, hc, _, _, _⟩ := hw.2 v hv hlen
  exact hc

end StarHeight.Powers
