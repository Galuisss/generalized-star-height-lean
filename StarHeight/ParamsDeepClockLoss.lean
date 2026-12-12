module

public import StarHeight.ParamsEarlyLoss
public import StarHeight.DeepIndexCoverage

/-! The false deep pairs and the early vetoes each remove one clock budget. -/

@[expose] public section

open StarHeight.DeepFilter StarHeight.DeepIndexCoverage
open scoped Classical BigOperators

namespace StarHeight.Params.EarlyScales.ClockLayout

variable {E α M : Type*} [Fintype E] [Fintype α] [Monoid M] [Fintype M]
  {g K r k : ℕ} {C : EpisodeCompetition.Compact E K r} {j : E → Fin g}
  {S : EarlyScales C g (Fintype.card M) j} {ε : Fin k → ℤ}
  (L : ClockLayout (α := α) S ε)

private theorem pair_unique {u : ℤ} {a b : Fin k × Fin k} (ha : a.1 ≠ a.2) (hb : b.1 ≠ b.2)
    (h : ∃ x : Fin (S.compensationLimit+1), ∃ c : Bool,
      positionVariant L.time ε a.2 c - L.time a.1 + x.val = u)
    (h' : ∃ x : Fin (S.compensationLimit+1), ∃ c : Bool,
      positionVariant L.time ε b.2 c - L.time b.1 + x.val = u) :
    a = b := by
  obtain ⟨x,c,hx⟩ := h
  obtain ⟨y,c',hy⟩ := h'
  obtain ⟨G,hG,hEq⟩ := L.time_form
  let x' := (if c then ε a.2 else 0)+(x.val : ℤ)
  let y' := (if c' then ε b.2 else 0)+(y.val : ℤ)
  have hXY : |x'-y'| < G := by
    have hx₀ := abs_le.mp (L.jitter_bound a.2)
    have hy₀ := abs_le.mp (L.jitter_bound b.2)
    have hx₁ : (x.val : ℤ) ≤ S.compensationLimit := by exact_mod_cast Nat.le_of_lt_succ x.isLt
    have hy₁ : (y.val : ℤ) ≤ S.compensationLimit := by exact_mod_cast Nat.le_of_lt_succ y.isLt
    have hX : (0 : ℤ) ≤ x.val := by positivity
    have hY : (0 : ℤ) ≤ y.val := by positivity
    have hE := L.jitter_nonneg
    have hM := S.margin_pos
    have hK : (0 : ℤ) ≤ S.compensationLimit := by positivity
    cases c <;> cases c' <;> dsimp [x',y'] <;> exact abs_lt.mpr ⟨by omega,by omega⟩
  have e : G*((3:ℤ)^a.2.val-3^a.1.val)+x' = G*((3:ℤ)^b.2.val-3^b.1.val)+y' := by
    have h := hx.trans hy.symm
    unfold positionVariant at h
    simp only [hEq] at h
    dsimp [x',y']
    linear_combination h
  obtain ⟨h₁,h₂⟩ := ordered_pair_of_equal_with_jitter
    (Ne.symm (fun e => ha (Fin.ext e))) (Ne.symm (fun e => hb (Fin.ext e))) G x' y' hXY e
  exact Prod.ext (Fin.ext h₂) (Fin.ext h₁)

private theorem early_unique {u : ℤ} {i j : Fin k}
    (h : ∃ p ∈ S.positions, ∃ x : Fin (S.compensationLimit+1), p-L.time i+x.val=u)
    (h' : ∃ p ∈ S.positions, ∃ x : Fin (S.compensationLimit+1), p-L.time j+x.val=u) :
    i = j := by
  obtain ⟨p,hp,x,hx⟩ := h
  obtain ⟨q,hq,y,hy⟩ := h'
  by_contra hn
  obtain ⟨G,hG,hEq⟩ := L.time_form
  have hpq := abs_le.mp (S.positions_diameter hp hq)
  have hx₁ : (x.val : ℤ) ≤ S.compensationLimit := by exact_mod_cast Nat.le_of_lt_succ x.isLt
  have hy₁ : (y.val : ℤ) ≤ S.compensationLimit := by exact_mod_cast Nat.le_of_lt_succ y.isLt
  have hX : (0 : ℤ) ≤ x.val := by positivity
  have hY : (0 : ℤ) ≤ y.val := by positivity
  have hs := L.jitter_nonneg
  have hm := S.margin_pos
  have hK : (0 : ℤ) ≤ S.compensationLimit := by positivity
  have hG₀ : 0 < G := by omega
  have he : (3:ℤ)^i.val ≠ 3^j.val := fun e => hn (Fin.ext (powThree_strict.injective e))
  have hf : G ≤ |L.time i-L.time j| := by
    rw [hEq,hEq,←mul_sub,abs_mul,abs_of_pos hG₀]
    exact le_mul_of_one_le_right hG₀.le (by have := abs_pos.mpr (sub_ne_zero.mpr he); omega)
  have hd : |L.time i-L.time j| ≤ S.margin+S.compensationLimit := abs_le.mpr ⟨by omega,by omega⟩
  omega

private theorem finite_charge {I U : Type*} [DecidableEq I] [DecidableEq U]
    (s : Finset I) (t : Finset U) (R : I → U → Prop)
    (h : ∀ i ∈ s, ∃ u ∈ t, R i u)
    (hUnique : ∀ i ∈ s, ∀ j ∈ s, ∀ u ∈ t, R i u → R j u → i = j) :
    s.card ≤ t.card := by
  classical
  let H : s → t := fun i => ⟨(h i i.property).choose,(h i i.property).choose_spec.1⟩
  have hI : Function.Injective H := by
    intro i j he
    apply Subtype.ext
    exact hUnique _ i.property _ j.property _ (h i i.property).choose_spec.1
      (h i i.property).choose_spec.2
      (by have hh := congrArg Subtype.val he; dsimp [H] at hh; rw [hh]; exact (h j j.property).choose_spec.2)
  simpa using Fintype.card_le_of_injective H hI

theorem competitor_ne {copies indices : Finset (Fin k)} {ij : Fin k × Fin k}
    (h : ij ∈ competitors copies indices) : ij.1 ≠ ij.2 :=
  (@Finset.mem_filter _ (fun a : Fin k × Fin k => a.1 ≠ a.2)
      (fun a => @instDecidableNot (a.1 = a.2) (Classical.propDecidable _)) _ _).mp h |>.2

theorem bad_pair_budget (D : Scales) (P : Positions (Fin k))
    (hC : ∀ i, P.clockCorrection i = ε i)
    (hOff : ∀ i, P.offset i ≡ L.time i [ZMOD (L.final.period : ℤ)])
    (copies indices : Finset (Fin k)) (base : ℤ) (O : Observation)
    (hAnchors : ∀ a ∈ O.anchors, 0 ≤ a-O.position ∧ a-O.position ≤ S.compensationLimit) :
    ((competitors copies indices).filter (BadPairClock D L.final.clock L.spec.W P base O)).card ≤
      128*EpisodeClock.netSize := by
  let A := clockTranslations S.positions L.time ε S.compensationLimit S.margin
  let Z := O.position-base-D.lag
  let bad := A.filter (fun u => L.final.clock (Z+u) ∈ L.spec.W)
  let pairs := (competitors copies indices).filter (BadPairClock D L.final.clock L.spec.W P base O)
  let R (ij : Fin k × Fin k) (u : ℤ) :=
    ∃ x : Fin (S.compensationLimit+1), ∃ c : Bool,
      positionVariant L.time ε ij.2 c-L.time ij.1+x.val=u
  refine (finite_charge pairs bad R ?_ ?_).trans (L.final.translate_count Z)
  · intro ij hij
    obtain ⟨hij₀,a,ha,b,hb,hBad⟩ := Finset.mem_filter.mp hij
    obtain ⟨hlo,hhi⟩ := hAnchors a ha
    have hne := competitor_ne hij₀
    let x : Fin (S.compensationLimit+1) := ⟨(a-O.position).toNat,by omega⟩
    have hx : (x.val : ℤ) = a-O.position := Int.toNat_of_nonneg hlo
    have he : ∃ c : Bool, b = if c then ε ij.2 else 0 := by
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact ⟨false,rfl⟩
      · exact ⟨true,(Finset.mem_singleton.mp hb).trans (hC _)⟩
    obtain ⟨c,rfl⟩ := he
    let u := positionVariant L.time ε ij.2 c-L.time ij.1+x.val
    refine ⟨u,Finset.mem_filter.mpr ⟨?_ ,?_⟩,x,c,rfl⟩
    · have hh := difference_mem_clockList L.time ε hne.symm c (Nat.le_of_lt_succ x.isLt)
      unfold A clockTranslations
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hh))))
    · have hEq : O.position-base-D.lag+u =
          a-(base+L.time ij.1)+L.time ij.2+(if c then ε ij.2 else 0)-D.lag := by
        dsimp [u,positionVariant]
        rw [hx]
        ring
      change L.final.clock (O.position-base-D.lag+u) ∈ L.spec.W
      rw [hEq]
      simpa only [map_add,map_sub,L.clock_eq_of_modEq (hOff ij.1),L.clock_eq_of_modEq (hOff ij.2)] using hBad
  · intro a ha b hb u hu h h'
    have ha' := competitor_ne (Finset.mem_filter.mp ha).1
    have hb' := competitor_ne (Finset.mem_filter.mp hb).1
    exact L.pair_unique ha' hb' h h'

theorem bad_early_budget (D : Scales) (P : Positions (Fin k))
    (hOff : ∀ i, P.offset i ≡ L.time i [ZMOD (L.final.period : ℤ)])
    (copies : Finset (Fin k)) (base : ℤ) (O : Observation)
    (hAnchors : ∀ a ∈ O.anchors, 0 ≤ a-O.position ∧ a-O.position ≤ S.compensationLimit) :
    (copies.filter (BadEarlyClock D L.final.clock L.spec.W P S.positions base O)).card ≤
      128*EpisodeClock.netSize := by
  let A := clockTranslations S.positions L.time ε S.compensationLimit S.margin
  let Z := O.position-base-D.lag
  let bad := A.filter (fun u => L.final.clock (Z+u) ∈ L.spec.W)
  let s := copies.filter (BadEarlyClock D L.final.clock L.spec.W P S.positions base O)
  let R (i : Fin k) (u : ℤ) :=
    ∃ p ∈ S.positions, ∃ x : Fin (S.compensationLimit+1), p-L.time i+x.val=u
  refine (finite_charge s bad R ?_ (fun i _ j _ _ _ hi hj => L.early_unique hi hj)).trans
    (L.final.translate_count Z)
  intro i hi
  obtain ⟨_,p,hp,a,ha,hBad⟩ := Finset.mem_filter.mp hi
  obtain ⟨hlo,hhi⟩ := hAnchors a ha
  let x : Fin (S.compensationLimit+1) := ⟨(a-O.position).toNat,by omega⟩
  have hx : (x.val : ℤ) = a-O.position := Int.toNat_of_nonneg hlo
  let u := p-L.time i+x.val
  refine ⟨u,Finset.mem_filter.mpr ⟨?_ ,?_⟩,p,hp,x,rfl⟩
  · have hh : u ∈ afterEarlyClockList S.positions L.time S.compensationLimit :=
      Finset.mem_image.mpr ⟨((p,i),x.val),Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨hp,Finset.mem_univ _⟩,Finset.mem_range.mpr x.isLt⟩,rfl⟩
    unfold A clockTranslations
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hh))
  · have hEq : O.position-base-D.lag+u = a-(base+L.time i)+p-D.lag := by
      dsimp [u]
      rw [hx]
      ring
    change L.final.clock (O.position-base-D.lag+u) ∈ L.spec.W
    rw [hEq]
    simpa only [map_add,map_sub,L.clock_eq_of_modEq (hOff i)] using hBad

end StarHeight.Params.EarlyScales.ClockLayout
