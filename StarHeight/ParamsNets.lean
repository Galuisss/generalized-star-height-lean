module

public import StarHeight.EpisodeClockRational

/-! Finite grids for successive choices of the search windows. -/

@[expose] public section

open OAI.GeneralizedStarHeight
open scoped BigOperators Classical

namespace StarHeight.Params

variable {D : Type*} [Fintype D]

/-- A finite list of integer offsets reaching every open clock ball of the given radius. -/
def ClockNet (speed : D → ℝ) (offsets : Finset ℤ) (radius : ℝ) : Prop :=
  ∀ z : D → UnitAddCircle, ∃ x ∈ offsets, dist (PeriodicClock.speedMap speed x) z < radius

noncomputable def progressionOffsets (origin step : ℤ) (count : ℕ) : Finset ℤ :=
  (Finset.range count).image (fun i : ℕ => origin + (i : ℤ) * step)

theorem progressionOffsets_mem {origin step x : ℤ} {count : ℕ} :
    x ∈ progressionOffsets origin step count ↔ ∃ i < count, x = origin + (i : ℤ) * step := by
  simp only [progressionOffsets, Finset.mem_image, Finset.mem_range, eq_comm (a := x)]

theorem progressionOffsets_dvd {origin step mod : ℤ} {count : ℕ}
    (ho : mod ∣ origin) (hs : mod ∣ step) (x : ℤ) (hx : x ∈ progressionOffsets origin step count) :
    mod ∣ x := by
  obtain ⟨i, hi, rfl⟩ := progressionOffsets_mem.mp hx
  exact dvd_add ho (hs.trans (dvd_mul_left _ _))

theorem progressionOffsets_bounds {origin step x : ℤ} {count : ℕ} (hstep : 0 ≤ step)
    (hx : x ∈ progressionOffsets origin step count) : origin ≤ x ∧ x ≤ origin + count * step := by
  obtain ⟨i, hi, rfl⟩ := progressionOffsets_mem.mp hx
  have hi' : (i : ℤ) ≤ (count : ℤ) := by exact_mod_cast hi.le
  exact ⟨le_add_of_nonneg_right (by positivity), add_le_add_right
    (mul_le_mul_of_nonneg_right hi' hstep) origin⟩

theorem ClockNet.mono {v : D → ℝ} {S T : Finset ℤ} {ρ : ℝ}
    (h : ClockNet v S ρ) (hST : S ⊆ T) : ClockNet v T ρ :=
  fun z => let ⟨x, hx, hd⟩ := h z; ⟨x, hST hx, hd⟩

theorem ClockNet.translate {v : D → ℝ} {S : Finset ℤ} {ρ : ℝ}
    (h : ClockNet v S ρ) (a : ℤ) : ClockNet v (S.image (fun x => a + x)) ρ := by
  intro z
  let φ := PeriodicClock.speedMap v
  obtain ⟨x, hx, hd⟩ := h (z - φ a)
  refine ⟨a + x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
  change dist (φ (a + x)) z < ρ
  rw [map_add]
  have e : dist (φ a + φ x) z = dist (φ x) (z - φ a) := by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  rwa [e]

theorem ClockNet.progression_translate {v : D → ℝ} {step : ℤ} {count : ℕ} {ρ : ℝ}
    (h : ClockNet v (progressionOffsets 0 step count) ρ) (a : ℤ) :
    ClockNet v (progressionOffsets a step count) ρ := by
  have e : (progressionOffsets 0 step count).image (fun x => a + x) =
      progressionOffsets a step count := by
    simp [progressionOffsets, Finset.image_image, Function.comp_def]
  rw [← e]
  exact h.translate a

/-- A fixed finite net remains a net, with a little slack, under a sufficiently
small simultaneous change of the speeds. -/
theorem ClockNet.perturb {v : D → ℝ} {S : Finset ℤ} {ρ ρ' : ℝ}
    (h : ClockNet v S ρ) (hρ : ρ < ρ') :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v', (∀ c, |v' c - v c| < ε) → ClockNet v' S ρ' := by
  let V : ℝ := 1 + ∑ x ∈ S, |(x : ℝ)|
  have hV : 0 < V := by
    unfold V
    have hnonneg : 0 ≤ ∑ x ∈ S, |(x : ℝ)| := Finset.sum_nonneg (fun x _ => abs_nonneg (x : ℝ))
    linarith
  let ε := (ρ' - ρ) / V
  have hε : 0 < ε := div_pos (sub_pos.mpr hρ) hV
  refine ⟨ε, hε, ?_⟩
  intro v' hv' z
  obtain ⟨x, hx, hxρ⟩ := h z
  refine ⟨x, hx, ?_⟩
  have hdist : dist (PeriodicClock.speedMap v' x) (PeriodicClock.speedMap v x) < ρ' - ρ := by
    apply (dist_pi_lt_iff (sub_pos.mpr hρ)).mpr
    intro c
    have hx' : |(x : ℝ)| ≤ V := by
      unfold V
      linarith [Finset.single_le_sum (f := fun t : ℤ => |(t : ℝ)|)
        (fun y _ => abs_nonneg (y : ℝ)) hx]
    calc
      _ ≤ |(x : ℝ)| * |v' c - v c| := PeriodicClock.dist_coordinate_le v' v x c
      _ ≤ V * |v' c - v c| := mul_le_mul_of_nonneg_right hx' (abs_nonneg _)
      _ < V * ε := mul_lt_mul_of_pos_left (hv' c) hV
      _ = ρ' - ρ := by dsimp [ε]; field_simp
  linarith [dist_triangle (PeriodicClock.speedMap v' x) (PeriodicClock.speedMap v x) z]

/-- Approximate a provisional velocity while installing grids at any finite
set of positive steps. The denominators can exceed all previous parameters. -/
theorem exists_grid_near (v : D → ℝ) (hv : ∀ c, 0 ≤ v c ∧ v c < 1)
    (steps : Finset ℕ) (hsteps : ∀ b ∈ steps, 0 < b)
    (L : ℕ) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ n a : D → ℕ, Function.Injective n ∧
      (∀ c, Nat.Prime (n c) ∧ L < n c ∧ 1 ≤ a c ∧ a c < n c) ∧
      (∀ c, |(a c : ℝ) / n c - v c| < ε) ∧
      PeriodicClock.speedMap (fun c => (a c : ℝ) / n c) (∏ c, n c : ℕ) = 0 ∧
      ∀ b ∈ steps, ClockNet (fun c => (a c : ℝ) / n c)
        (progressionOffsets 0 b (∏ c, n c)) ρ := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (2 * ρ))
  let Q := max (max L M) (steps.sup id)
  obtain ⟨n, a, hn, ha, hclose⟩ :=
    EpisodeClock.approximate_closed_unit_speeds v hv Q hε
  have hn₀ (c : D) : 0 < n c := (ha c).1.pos
  have hQ (c : D) : L < n c :=
    (le_max_left L M).trans_lt ((le_max_left _ _).trans_lt (ha c).2.1)
  refine ⟨n, a, hn, fun c => ⟨(ha c).1, hQ c, (ha c).2.2⟩, hclose,
    PeriodicClock.period n a hn₀, ?_⟩
  have hpair : Pairwise (Function.onFun Nat.Coprime n) := by
    intro i j hij
    exact (Nat.coprime_primes (ha i).1 (ha j).1).mpr (hn.ne hij)
  have hcop (b : ℕ) (c : D) (hb₀ : 0 < b) (hb₁ : b < n c) : Nat.Coprime b (n c) := by
    rw [Nat.coprime_comm, (ha c).1.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt hb₀ hb₁
  intro b hb z
  have hcop_a (c : D) : Nat.Coprime (a c) (n c) :=
    hcop (a c) c ((ha c).2.2.1) (ha c).2.2.2
  have hcop_b (c : D) : Nat.Coprime b (n c) :=
    hcop b c (hsteps b hb) ((Finset.le_sup (f := id) hb).trans_lt ((le_max_right _ _).trans_lt (ha c).2.1))
  have hmesh (c : D) : 1 / (2 * (n c : ℝ)) < ρ := by
    have hnM : M < n c := (le_max_right L M).trans_lt ((le_max_left _ _).trans_lt (ha c).2.1)
    have hnR : (1 : ℝ) / (2 * ρ) < (n c : ℝ) := hM.trans (by exact_mod_cast hnM)
    have hr := (div_lt_iff₀ (by positivity : 0 < 2 * ρ)).mp hnR
    have hp : (0 : ℝ) < n c := by exact_mod_cast hn₀ c
    exact (div_lt_iff₀ (by positivity : 0 < 2 * (n c : ℝ))).mpr (by linarith)
  obtain ⟨k, hk, he⟩ := EpisodeClock.rational_clock_net n a hn₀ hpair hcop_a b hcop_b hρ hmesh z
  refine ⟨(k : ℤ) * b, progressionOffsets_mem.mpr ⟨k, hk, by simp⟩, ?_⟩
  simpa only [Nat.cast_mul] using he

end StarHeight.Params
