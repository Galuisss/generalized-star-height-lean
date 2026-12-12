module

public import StarHeight.ParamsOuterLayout
public import StarHeight.ParamsClockLists
public import StarHeight.ParamsRestartScale

/-! Fit the final rational clock to the three geometrically dependent meshes. -/

@[expose] public section

open OAI.GeneralizedStarHeight
open StarHeight.EpisodeOuter
open scoped BigOperators Classical

namespace StarHeight.Params

def OuterScales.fromMeshes (B : ℕ) (hB : 0 < B) (H : ℤ) (hH : 0 ≤ H)
    (d₀ m x y z : ℕ) : OuterScales :=
  ⟨B,hB,H,hH,d₀,m,max 1 x,max 1 y,max 1 z,
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩

variable {α T D : Type*} [Fintype α] [Fintype T] [DecidableEq T] [Fintype D]
variable {A O : Finset ℤ}

structure OuterClock (α T D : Type*) [Fintype α] [Fintype T] [DecidableEq T] [Fintype D]
    {A O : Finset ℤ} (S : EpisodeClock.Specification T D A O)
    (B : ℕ) (B_pos : 0 < B) (H : ℤ) (H_nonneg : 0 ≤ H) (d₀ m : ℕ)
    (lower : OuterScales → ℕ) where
  meshMain : ℕ
  meshOrdinary : ℕ
  meshExtra : ℕ
  denominator : EpisodeClock.ClockIndex T D → ℕ
  numerator : EpisodeClock.ClockIndex T D → ℕ
  primes : ∀ c, Nat.Prime (denominator c) ∧
    lower (OuterScales.fromMeshes B B_pos H H_nonneg d₀ m meshMain meshOrdinary meshExtra) < denominator c
  speed_close : ∀ c, |(numerator c : ℝ)/denominator c - S.speed c| < S.tolerance
  periodic : PeriodicClock.speedMap (fun c => (numerator c : ℝ)/denominator c)
    (∏ c, denominator c : ℕ) = 0
  main : ClockNet (fun c => (numerator c : ℝ)/denominator c)
    (progressionOffsets 0 B (max 1 meshMain)) S.radius
  ordinary : let C := OuterScales.fromMeshes B B_pos H H_nonneg d₀ m meshMain meshOrdinary meshExtra
    ∀ p : ℕ, 0 < p → p < C.dA → ClockNet (fun c => (numerator c : ℝ)/denominator c)
      (progressionOffsets 0 (p*m.factorial*B : ℕ) C.meshOrdinary) S.radius
  extra : let C := OuterScales.fromMeshes B B_pos H H_nonneg d₀ m meshMain meshOrdinary meshExtra
    ∀ p : ℕ, 0 < p → p < (C.extra α).spacing → ClockNet (fun c => (numerator c : ℝ)/denominator c)
      (progressionOffsets 0 (p*m.factorial*B : ℕ) C.meshExtra) S.radius

theorem exists_outerClock (S : EpisodeClock.Specification T D A O)
    (B : ℕ) (hB : 0 < B) (H : ℤ) (hH : 0 ≤ H) (d₀ m : ℕ) (lower : OuterScales → ℕ) :
    Nonempty (OuterClock α T D S B hB H hH d₀ m lower) := by
  let Q := OuterScales.fromMeshes B hB H hH d₀ m
  let steps₂ (x : ℕ) := (Q x 1 1).periodicSteps (Q x 1 1).dA
  let steps₃ (x y : ℕ) := (Q x y 1).periodicSteps ((Q x y 1).extra α).spacing
  obtain ⟨x,y,z,n,a,hx,hy,hz,_,hprime,hclose,hperiod,hmain,hord,hextra⟩ :=
    exists_staged_clocks S.speed S.speed_bounds {B} steps₂ steps₃
      (fun b hb => (Finset.mem_singleton.mp hb).symm ▸ hB)
      (fun i p hp => (Q i 1 1).periodicSteps_positive _ _ hp)
      (fun i j p hp => (Q i j 1).periodicSteps_positive _ _ hp)
      (fun i j k => lower (Q i j k)) S.radius_pos S.tolerance_pos
  refine ⟨⟨x,y,z,n,a,fun c => ⟨(hprime c).1,(hprime c).2.1⟩,hclose,hperiod,?_,?_,?_⟩⟩
  · simpa only [max_eq_right (Nat.succ_le_of_lt hx)] using hmain B (Finset.mem_singleton_self B)
  · dsimp only
    intro p hp hp'
    change ClockNet _ (progressionOffsets 0 (p*m.factorial*B : ℕ) (max 1 y)) _
    rw [max_eq_right (Nat.succ_le_of_lt hy)]
    exact hord _ ((Q x 1 1).periodicSteps_mem hp hp')
  · dsimp only
    intro p hp hp'
    change ClockNet _ (progressionOffsets 0 (p*m.factorial*B : ℕ) (max 1 z)) _
    rw [max_eq_right (Nat.succ_le_of_lt hz)]
    exact hextra _ ((Q x y 1).periodicSteps_mem hp hp')

namespace OuterClock

variable {S : EpisodeClock.Specification T D A O} {B : ℕ} {B_pos : 0 < B}
  {H : ℤ} {H_nonneg : 0 ≤ H} {d₀ m : ℕ} {lower : OuterScales → ℕ}
  (F : OuterClock α T D S B B_pos H H_nonneg d₀ m lower)

def scales : OuterScales :=
  OuterScales.fromMeshes B B_pos H H_nonneg d₀ m F.meshMain F.meshOrdinary F.meshExtra

noncomputable def speed (c : EpisodeClock.ClockIndex T D) : ℝ := (F.numerator c : ℝ)/F.denominator c

noncomputable def clock : ℤ →+ EpisodeClock.Vector T D := PeriodicClock.speedMap F.speed

def period : ℕ := ∏ c, F.denominator c

theorem period_pos : 0 < F.period :=
  Finset.prod_pos fun c _ => (F.primes c).1.pos

theorem coprime_of_le {q : ℕ} (hq : 0 < q) (hlo : q ≤ lower F.scales) :
    F.period.Coprime q :=
  coprime_prod_primes_of_lt hq fun c => ⟨(F.primes c).1,hlo.trans_lt (F.primes c).2⟩

theorem coprime_factorial {q : ℕ} (hlo : q ≤ lower F.scales) :
    F.period.Coprime q.factorial :=
  coprime_factorial_prod_primes fun c => ⟨(F.primes c).1,hlo.trans_lt (F.primes c).2⟩

theorem clock_of_dvd {z : ℤ} (hz : (F.period : ℤ) ∣ z) : F.clock z = 0 := by
  obtain ⟨k,rfl⟩ := hz
  have he : (F.period : ℤ) * k = k • (F.period : ℤ) := by simp [mul_comm]
  rw [he,map_zsmul,show F.clock F.period = 0 from F.periodic,zsmul_zero]

theorem translate_count (x : ℤ) :
    (A.filter (fun u => F.clock (x+u) ∈ S.W)).card ≤ 128 * EpisodeClock.netSize := by
  classical
  let G := A.filter (fun u => F.clock (x+u) ∈ S.W)
  let f : A → ℤ := Subtype.val
  let P := EpisodeClock.failures (fun u : A => F.clock x + F.clock u.val ∉ S.W)
  have h := S.count F.speed F.speed_close (F.clock x)
  have hf : Function.Injective f := Subtype.val_injective
  have hsub : G ⊆ P.image f := by
    intro u hu
    obtain ⟨hu,hbad⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_image.mpr ⟨⟨u,hu⟩,?_,rfl⟩
    rw [EpisodeClock.mem_failures, not_not]
    simpa only [← map_add] using hbad
  exact (Finset.card_le_card hsub).trans ((Finset.card_image_of_injective P hf).le.trans h)

theorem avoided (x : ℤ) (hx : x ∈ O) : F.clock x ∉ S.W :=
  S.avoided F.speed F.speed_close x hx

end OuterClock

end StarHeight.Params
