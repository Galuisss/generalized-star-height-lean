module

public import StarHeight.EarlyLocal

/-! Covariance of the early decoder, including the purity and near-phase
tests that distinguish middle episodes. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Scheme
open EpisodeCompetition EpisodeTerminal EarlyEnds
open OAI.GeneralizedStarHeight LocalMarkers StreamShift
open scoped Classical

variable {α W M : Type*} [AddCommGroup W] [Fintype M] {g K r : ℕ}
  {S : Scheme α M g K r} {A : Parameters α W} (H : (S.terminal A).Covariant)
  (f : ℤ → α) (s a : ℤ)

include H

theorem first_shift :
    Compare (S.first A f) (S.first A (StreamShift.shift f a)) S.positions s a S.H :=
  S.first_compare A (fun t _ => ((S.terminal A).headFault_translate H f t a).symm)
    (fun i t j _ => (S.band i).read_translate S.H f t a j)

theorem contact_shift :
    S.contact A (StreamShift.shift f a) (s+a) = (S.contact A f s).map (fun p => (p.1+a,p.2+a)) :=
  (first_shift H f s a).contact (S.C.placed_four S.move)

theorem deleted_shift :
    S.deleted A (StreamShift.shift f a) (s+a) ↔ S.deleted A f s := by
  unfold deleted
  rw [contact_shift H,(S.terminal A).evaluate_translate H]
  cases S.contact A f s with
  | none => simp
  | some p =>
    rcases p with ⟨l,t⟩
    simp only [Parameters.Result.translate,Option.map_some,Option.some.injEq,Prod.mk.injEq]
    have hb := A.headBase_translate f t a H.normalize
    constructor
    · rintro ⟨k,t',m,q,⟨rfl,rfl⟩,hm,hq,hle⟩
      rw [hb] at hle
      rw [A.η_translate] at hm
      obtain ⟨m',hm',rfl⟩ := Option.map_eq_some_iff.mp hm
      obtain ⟨q',hq',rfl⟩ := Option.map_eq_some_iff.mp hq
      exact ⟨_,_,m',q',⟨rfl,rfl⟩,hm',hq',by rwa [add_sub_add_right_eq_sub] at hle⟩
    · rintro ⟨k,t',m,q,⟨rfl,rfl⟩,hm,hq,hle⟩
      exact ⟨_,_,m+a,q+a,⟨rfl,rfl⟩,by rw [A.η_translate,hm];rfl,
        by rw [hq];rfl, by rwa [hb,add_sub_add_right_eq_sub]⟩

theorem secondary_shift :
    Secondary (S.terminal A) (StreamShift.shift f a) (s+a) ↔ Secondary (S.terminal A) f s := by
  simp only [Secondary,Parameters.exceptional,(S.terminal A).evaluate_translate H,
    Parameters.Result.translate,(S.terminal A).headFault_translate H,add_right_comm s a,
    add_sub_add_right_eq_sub]

theorem chart_shift : S.Chart A f (StreamShift.shift f a) s a := by
  refine ⟨fun t _ => first_shift H f t a,?_,?_⟩
  · intro t _
    rw [candidate,candidate,secondary_shift H,deleted_shift H]
  · intro t _ _
    simp only [secondaryRef,(S.terminal A).evaluate_translate H,Parameters.Result.translate]
    cases ((S.terminal A).evaluate f t).disagreement <;> simp

end StarHeight.EarlyPlan.Scheme

namespace StarHeight.EarlyPlan.Program
open EpisodeCompetition EpisodeTerminal EarlyEnds
open OAI.GeneralizedStarHeight LocalMarkers StreamShift
open scoped Classical

variable {α W M : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N : ℕ}
  (P : Program α W M g K r d N)

theorem middle_shift (H : P.E.Covariant) (f : ℤ → α) (s a : ℤ) :
    P.middle (StreamShift.shift f a) (s+a) ↔ P.middle f s := by
  have hex : P.E.exceptional (StreamShift.shift f a) (s+a) ↔ P.E.exceptional f s := by
    simp only [Parameters.exceptional,P.E.evaluate_translate H,Parameters.Result.translate,
      P.E.headFault_translate H,add_right_comm s a,add_sub_add_right_eq_sub]
  have hs : P.E.seed (StreamShift.shift f a) (P.E.center (s+a)) =
      (P.E.seed f (P.E.center s)).map (fun v => StreamShift.shift v a) := by
    rw [show P.E.center (s+a) = P.E.center s+a by unfold Parameters.center;ring]
    exact finiteSeed_translate P.E.searches.seed_square f _ _
  have hd (δ : ℤ) : s+a-δ=s-δ+a := by ring
  unfold middle
  rw [hex,P.E.η_translate,StreamShift.map_none,P.E.evaluate_translate H,add_right_comm s a P.I]
  simp only [Parameters.Result.translate,hs]
  constructor
  · rintro ⟨he,hη,v,q,hv,hq,hlo,⟨δ,hδ,hn⟩,ha⟩
    obtain ⟨v',hv',rfl⟩ := Option.map_eq_some_iff.mp hv
    obtain ⟨q',hq',rfl⟩ := Option.map_eq_some_iff.mp hq
    rw [H.normalize,add_sub_add_right_eq_sub] at hlo
    rw [hd,H.normalize] at hn
    refine ⟨he,hη,v',q',hv',hq',hlo,⟨δ,hδ,add_right_cancel hn⟩,?_⟩
    intro i hi hi'
    simpa only [shift_add] using ha (i+a) (by omega) (by omega)
  · rintro ⟨he,hη,v,q,hv,hq,hlo,⟨δ,hδ,hn⟩,ha⟩
    exact ⟨he,hη,StreamShift.shift v a,q+a,by rw [hv];rfl,by rw [hq];rfl,
      by rwa [H.normalize,add_sub_add_right_eq_sub],
      ⟨δ,hδ,by rw [hd,H.normalize,hn]⟩,agrees ha a⟩

end StarHeight.EarlyPlan.Program
