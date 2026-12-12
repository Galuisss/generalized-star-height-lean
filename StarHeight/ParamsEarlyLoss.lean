module

public import StarHeight.ParamsClockInstall

/-! An integer deep translate can spoil at most two early offsets. -/

@[expose] public section

open OAI.GeneralizedStarHeight
open scoped Classical BigOperators

namespace StarHeight.Params.EarlyScales.ClockLayout

variable {E α M : Type*} [Fintype E] [Fintype α] [Monoid M] [Fintype M]
  {g K r k : ℕ} {C : EpisodeCompetition.Compact E K r} {j : E → Fin g}
  {S : EarlyScales C g (Fintype.card M) j} {ε : Fin k → ℤ}
  (L : ClockLayout (α := α) S ε)

theorem clock_eq_of_modEq {x y : ℤ} (h : x ≡ y [ZMOD (L.final.period : ℤ)]) :
    L.final.clock x = L.final.clock y := by
  have h' := L.final.clock_of_dvd (Int.modEq_iff_dvd.mp h)
  rw [map_sub] at h'
  exact (sub_eq_zero.mp h').symm

theorem pair_of_same_translation {p q : ℤ} (hp : p ∈ S.positions) (hq : q ∈ S.positions)
    {i j : Fin k} {a b : Bool}
    (h : positionVariant L.time ε i a-p = positionVariant L.time ε j b-q) : i = j := by
  by_contra hne
  obtain ⟨G,hG,hEq⟩ := L.time_form
  have hpq := abs_le.mp (S.positions_diameter hp hq)
  have he := abs_le.mp (L.jitter_bound i)
  have he' := abs_le.mp (L.jitter_bound j)
  have hz := L.jitter_nonneg
  have hG₀ : 0 < G := by
    have := S.margin_pos
    have : (0 : ℤ) ≤ S.compensationLimit := by positivity
    omega
  have hpow : (3 : ℤ)^i.val ≠ 3^j.val := fun he => hne (Fin.ext (powThree_strict.injective he))
  have hn : 0 < |(3 : ℤ)^i.val-3^j.val| := abs_pos.mpr (sub_ne_zero.mpr hpow)
  have hf : G ≤ |L.time i-L.time j| := by
    rw [hEq,hEq,←mul_sub,abs_mul,abs_of_pos hG₀]
    exact le_mul_of_one_le_right hG₀.le (by omega)
  have hF : |L.time i-L.time j| ≤ 2*L.jitter+S.margin := by
    unfold positionVariant at h
    cases a <;> cases b <;> simp at h <;> exact abs_le.mpr ⟨by omega,by omega⟩
  have := S.margin_pos
  have : (0 : ℤ) ≤ S.compensationLimit := by positivity
  omega

theorem bad_early_by_integer (u : ℤ) :
    (S.positions.filter (fun p => ∃ (i : Fin k) (a : Bool), positionVariant L.time ε i a-p = u)).card ≤ 2 := by
  let P := S.positions.filter (fun p => ∃ (i : Fin k) (a : Bool), positionVariant L.time ε i a-p = u)
  by_cases hP : P.Nonempty
  · obtain ⟨p,hp⟩ := hP
    obtain ⟨hp₀,i,a,h⟩ := Finset.mem_filter.mp hp
    let Q := (Finset.univ : Finset Bool).image (fun b => positionVariant L.time ε i b-u)
    have hsub : P ⊆ Q := by
      intro q hq
      obtain ⟨hq₀,j,b,hj⟩ := Finset.mem_filter.mp hq
      obtain rfl : i = j := L.pair_of_same_translation hp₀ hq₀ (h.trans hj.symm)
      exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _,by omega⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  · rw [Finset.not_nonempty_iff_eq_empty] at hP
    change P.card ≤ _
    simp [hP]

theorem early_loss_count_at_times (z : ℤ) :
    (S.positions.filter (fun p => ∃ (i : Fin k) (a : Bool),
      L.final.clock (z-p+positionVariant L.time ε i a-L.lag) ∈ L.spec.W)).card ≤
      2*(128*EpisodeClock.netSize) := by
  let A := clockTranslations S.positions L.time ε S.compensationLimit S.margin
  let bad := A.filter (fun u => L.final.clock (z+u) ∈ L.spec.W)
  let P (u : ℤ) := S.positions.filter (fun p => ∃ (i : Fin k) (a : Bool), positionVariant L.time ε i a-p = u)
  have hsub : S.positions.filter (fun p => ∃ (i : Fin k) (a : Bool),
      L.final.clock (z-p+positionVariant L.time ε i a-L.lag) ∈ L.spec.W) ⊆ bad.biUnion P := by
    intro p hp
    obtain ⟨hp₀,i,a,he⟩ := Finset.mem_filter.mp hp
    let u := positionVariant L.time ε i a-p
    have hu : u ∈ A := by
      have hb : u ∈ beforeEarlyClockList S.positions L.time ε :=
        Finset.mem_image.mpr ⟨((i,a),p),Finset.mem_product.mpr ⟨Finset.mem_univ _,hp₀⟩,rfl⟩
      unfold A clockTranslations
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_right _ hb)))
    have hx : L.final.clock (z+u) ∈ L.spec.W := by
      rw [show z-p+positionVariant L.time ε i a-L.lag = z+u-L.lag by dsimp [u]; ring,
        map_sub,L.clock_lag,sub_zero] at he
      exact he
    exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,hx⟩,
      Finset.mem_filter.mpr ⟨hp₀,i,a,rfl⟩⟩
  calc
    _ ≤ (bad.biUnion P).card := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ bad, (P u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ bad, 2 := Finset.sum_le_sum fun u _ => L.bad_early_by_integer u
    _ = bad.card * 2 := by simp
    _ ≤ (128*EpisodeClock.netSize)*2 := Nat.mul_le_mul_right _ (L.final.translate_count z)
    _ = _ := Nat.mul_comm _ _

theorem early_loss_count (offset : Fin k → ℤ)
    (hOff : ∀ i, offset i ≡ L.time i [ZMOD (L.final.period : ℤ)]) (z : ℤ) :
    (S.positions.filter (fun p => ∃ (i : Fin k) (a : Bool),
      L.final.clock (z-p+positionVariant offset ε i a-L.lag) ∈ L.spec.W)).card ≤
      2*(128*EpisodeClock.netSize) := by
  refine (Finset.card_le_card ?_).trans (L.early_loss_count_at_times z)
  intro p hp
  obtain ⟨hp₀,i,a,he⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨hp₀,i,a,?_⟩
  have hh := L.clock_eq_of_modEq (hOff i)
  unfold positionVariant at he ⊢
  simpa only [map_sub,map_add,hh] using he

end StarHeight.Params.EarlyScales.ClockLayout
