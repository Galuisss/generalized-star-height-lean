module

public import StarHeight.ParamsNets

/-! Choosing the phase grids in the order in which their spans become known. -/

@[expose] public section

open scoped BigOperators Classical

namespace StarHeight.Params

variable {D : Type*} [Fintype D]

theorem perturb_progression_nets {v : D → ℝ} {S : Finset ℕ} {count : ℕ} {r R : ℝ}
    (hnet : ∀ b ∈ S, ClockNet v (progressionOffsets 0 b count) r) (hr : r < R) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v', (∀ c, |v' c - v c| < ε) →
      ∀ b ∈ S, ClockNet v' (progressionOffsets 0 b count) R := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by positivity, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨u, hu, hnew⟩ := ih (fun b hb => hnet b (Finset.mem_insert_of_mem hb))
    obtain ⟨x, hx, hmain⟩ := (hnet a (Finset.mem_insert_self _ _)).perturb hr
    refine ⟨min u x, lt_min hu hx, fun v' hv' b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hmain v' (fun c => (hv' c).trans_le (min_le_right _ _))
    · exact hnew v' (fun c => (hv' c).trans_le (min_le_left _ _)) b hb

/-- Three families of nets, whose step sizes depend on the previous mesh sizes,
can all be retained by a final rational velocity with large prime denominators. -/
theorem exists_staged_clocks (v : D → ℝ) (hv : ∀ c, 0 ≤ v c ∧ v c < 1)
    (S₁ : Finset ℕ) (S₂ : ℕ → Finset ℕ) (S₃ : ℕ → ℕ → Finset ℕ)
    (h₁ : ∀ b ∈ S₁, 0 < b) (h₂ : ∀ x b, b ∈ S₂ x → 0 < b)
    (h₃ : ∀ x y b, b ∈ S₃ x y → 0 < b)
    (L : ℕ → ℕ → ℕ → ℕ) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ (mesh₁ mesh₂ mesh₃ : ℕ) (n a : D → ℕ),
      0 < mesh₁ ∧ 0 < mesh₂ ∧ 0 < mesh₃ ∧ Function.Injective n ∧
      (∀ c, Nat.Prime (n c) ∧ L mesh₁ mesh₂ mesh₃ < n c ∧ 1 ≤ a c ∧ a c < n c) ∧
      (∀ c, |(a c : ℝ) / n c - v c| < ε) ∧
      OAI.GeneralizedStarHeight.PeriodicClock.speedMap (fun c => (a c : ℝ) / n c) (∏ c, n c : ℕ) = 0 ∧
      (∀ b ∈ S₁, ClockNet (fun c => (a c : ℝ) / n c) (progressionOffsets 0 b mesh₁) ρ) ∧
      (∀ b ∈ S₂ mesh₁, ClockNet (fun c => (a c : ℝ) / n c) (progressionOffsets 0 b mesh₂) ρ) ∧
      (∀ b ∈ S₃ mesh₁ mesh₂, ClockNet (fun c => (a c : ℝ) / n c) (progressionOffsets 0 b mesh₃) ρ) := by
  let gap := ε / 5
  let r := ρ / 8
  have hgap : 0 < gap := by dsimp [gap]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hbounds (n a : D → ℕ)
      (h : ∀ c, Nat.Prime (n c) ∧ 1 ≤ a c ∧ a c < n c) (c : D) :
      0 ≤ (a c : ℝ) / n c ∧ (a c : ℝ) / n c < 1 := by
    have hp : (0 : ℝ) < n c := by exact_mod_cast (h c).1.pos
    exact ⟨by positivity, (div_lt_one hp).mpr (by exact_mod_cast (h c).2.2)⟩
  obtain ⟨n₁, a₁, _, hn₁, hv₁, _, hnet₁⟩ := exists_grid_near v hv S₁ h₁ 0 hr hgap
  let v₁ (c : D) := (a₁ c : ℝ) / n₁ c
  let mesh₁ := ∏ c, n₁ c
  have hmesh₁ : 0 < mesh₁ := Finset.prod_pos fun c _ => (hn₁ c).1.pos
  obtain ⟨g₁, hg₁, hkeep₁⟩ := perturb_progression_nets hnet₁ (R := 2 * r) (by linarith)
  let gap₂ := min gap g₁
  obtain ⟨n₂, a₂, _, hn₂, hv₂, _, hnet₂⟩ := exists_grid_near v₁
    (hbounds n₁ a₁ fun c => ⟨(hn₁ c).1, (hn₁ c).2.2⟩) (S₂ mesh₁) (h₂ _) 0 hr (lt_min hgap hg₁)
  let v₂ (c : D) := (a₂ c : ℝ) / n₂ c
  let mesh₂ := ∏ c, n₂ c
  have hmesh₂ : 0 < mesh₂ := Finset.prod_pos fun c _ => (hn₂ c).1.pos
  have hnet₁' : ∀ b ∈ S₁, ClockNet v₂ (progressionOffsets 0 b mesh₁) (2 * r) :=
    hkeep₁ v₂ (fun c => (hv₂ c).trans_le (min_le_right _ _))
  obtain ⟨g₁', hg₁', hkeep₁'⟩ := perturb_progression_nets hnet₁' (R := 3 * r) (by linarith)
  obtain ⟨g₂, hg₂, hkeep₂⟩ := perturb_progression_nets hnet₂ (R := 2 * r) (by linarith)
  let gap₃ := min gap (min g₁' g₂)
  obtain ⟨n₃, a₃, _, hn₃, hv₃, _, hnet₃⟩ := exists_grid_near v₂
    (hbounds n₂ a₂ fun c => ⟨(hn₂ c).1, (hn₂ c).2.2⟩) (S₃ mesh₁ mesh₂) (h₃ _ _) 0 hr
    (lt_min hgap (lt_min hg₁' hg₂))
  let v₃ (c : D) := (a₃ c : ℝ) / n₃ c
  let mesh₃ := ∏ c, n₃ c
  have hmesh₃ : 0 < mesh₃ := Finset.prod_pos fun c _ => (hn₃ c).1.pos
  have hnet₁'' : ∀ b ∈ S₁, ClockNet v₃ (progressionOffsets 0 b mesh₁) (3 * r) :=
    hkeep₁' v₃ (fun c => (hv₃ c).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hnet₂' : ∀ b ∈ S₂ mesh₁, ClockNet v₃ (progressionOffsets 0 b mesh₂) (2 * r) :=
    hkeep₂ v₃ (fun c => (hv₃ c).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨q₁, hq₁, hf₁⟩ := perturb_progression_nets hnet₁'' (R := ρ) (by dsimp [r]; linarith)
  obtain ⟨q₂, hq₂, hf₂⟩ := perturb_progression_nets hnet₂' (R := ρ) (by dsimp [r]; linarith)
  obtain ⟨q₃, hq₃, hf₃⟩ := perturb_progression_nets hnet₃ (R := ρ) (by dsimp [r]; linarith)
  let gap₄ := min gap (min q₁ (min q₂ q₃))
  obtain ⟨n, a, hinj, hna, hfin, hper, _⟩ := exists_grid_near v₃
    (hbounds n₃ a₃ fun c => ⟨(hn₃ c).1, (hn₃ c).2.2⟩) ∅ (by simp) (L mesh₁ mesh₂ mesh₃)
    hr (lt_min hgap (lt_min hq₁ (lt_min hq₂ hq₃)))
  let w (c : D) := (a c : ℝ) / n c
  refine ⟨mesh₁, mesh₂, mesh₃, n, a, hmesh₁, hmesh₂, hmesh₃, hinj, hna, ?_, hper,
    hf₁ w (fun c => (hfin c).trans_le ((min_le_right _ _).trans (min_le_left _ _))),
    hf₂ w (fun c => (hfin c).trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))),
    hf₃ w (fun c => (hfin c).trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))⟩
  intro c
  have he₁ : |v₁ c - v c| < gap := hv₁ c
  have he₂ : |v₂ c - v₁ c| < gap := (hv₂ c).trans_le (min_le_left _ _)
  have he₃ : |v₃ c - v₂ c| < gap := (hv₃ c).trans_le (min_le_left _ _)
  have he₄ : |w c - v₃ c| < gap := (hfin c).trans_le (min_le_left _ _)
  change |w c - v c| < ε
  dsimp [gap] at he₁ he₂ he₃ he₄
  linarith [abs_sub_le (w c) (v₃ c) (v c), abs_sub_le (v₃ c) (v₂ c) (v c),
    abs_sub_le (v₂ c) (v₁ c) (v c)]

end StarHeight.Params
