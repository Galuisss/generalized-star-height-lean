module

public import StarHeight.EarlyCompare
public import StarHeight.ProgramEarly

/-! The second family is determined strictly before the end, even for
neighboring candidates whose own restart boundary would be later. -/

@[expose] public section
namespace StarHeight.EarlyEnds
open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeTerminal EpisodeTerminal.Parameters

variable {α W : Type*} [AddCommGroup W] {A : Parameters α W} {s l b : ℤ} {f f' : ℤ → α}

theorem secondary_read (H : A.Bounds)
    (hW : (A.searches.B - 1) * A.searches.S ≤ 2 * A.searches.d)
    (hv : A.searches.Visible l b (A.center s))
    (hb : s + A.scale.stop + A.adjustLength ≤ b)
    (he : AgreesOn f f' l b) (hs : Secondary A f s) :
    A.evaluate f s = A.evaluate f' s := by
  obtain ⟨v,q,u,hη,hseed,hq,hu,_,_⟩ := secondary_anchor hW hs
  have hh := A.searches.searches_congr hv he
  have hη' : A.η f' s = none := hh.1.symm.trans hη
  have hζ : A.ζ f s = A.ζ f' s := hh.2
  have hseed' : A.seed f' (A.center s) = some v :=
    (A.seed_congr (f := f) (f' := f') (fun i hi hi' =>
      he i (hv.2.2.1.trans hi) (hi'.trans_le hv.2.2.2))).symm.trans hseed
  have hn := (H.normalization v s).2
  have hq' : A.nextMismatch f' v (A.center s) (A.normalize v s) = some q :=
    (mismatch_congr (f := f) (f' := f') (v := v) (z := A.center s)
      (limit := A.normalize v s + A.scale.stop) (fun i hi hi' =>
        he i (hv.2.2.1.trans hi) (by omega))).symm.trans hq
  have hf := mismatch_found hq
  have hadj := A.adjustmentSeed_congr (f := f) (f' := f') (z := q)
    (fun i hi hi' => he i (hv.2.2.1.trans (hf.1.2.1.trans hi)) (by have := hf.2;omega))
  simp only [evaluate,hη,hη',hseed,hseed',unmarked,hq,hq',hu,hζ,adjustedAnchor,hadj]

theorem secondary_congr (H : A.Bounds)
    (hW : (A.searches.B - 1) * A.searches.S ≤ 2 * A.searches.d)
    (hv : A.searches.Visible l b (A.center s))
    (hb : s + A.scale.stop + A.adjustLength ≤ b) (he : AgreesOn f f' l b)
    (hh : A.headFault f s ↔ A.headFault f' s) :
    Secondary A f s ↔ Secondary A f' s := by
  constructor
  · intro hs
    have hr := secondary_read H hW hv hb he hs
    simpa only [Secondary,exceptional,hr,hh] using hs
  · intro hs
    have hr := secondary_read H hW hv hb (f' := f) (fun i hi hi' => (he i hi hi').symm) hs
    simpa only [Secondary,exceptional,←hr,hh] using hs

end StarHeight.EarlyEnds

namespace StarHeight.EarlyPlan.Scheme
open scoped Classical
open EpisodeCompetition EpisodeTerminal EarlyEnds
open OAI.GeneralizedStarHeight LocalMarkers
variable {α W M : Type*} [AddCommGroup W] [Fintype M] {g K r : ℕ}
  {S : Scheme α M g K r} {A : Parameters α W} {f f' : ℤ → α} {s b k t : ℤ}

/-- Each field uses a window inside the same physical receiving factor. -/
structure Window (S : Scheme α M g K r) (A : Parameters α W) (s k b : ℤ) : Prop where
  span : 0 ≤ A.span
  visible : ∀ u, |u-s| ≤ 2*S.H → S.Visible A u k b
  finish : ∀ u, |u-s| ≤ 2*S.H → u + A.scale.stop + A.adjustLength ≤ b
  local_read : ∀ f f', AgreesOn f f' k b → ∀ u, |u-s| ≤ 4*S.H →
    (A.localFault f (u+A.lag) ↔ A.localFault f' (u+A.lag))

namespace Window

theorem first (h : S.Window A s k b) (he : AgreesOn f f' k b)
    {u : ℤ} (hu : |u-s| ≤ 2*S.H) :
    Compare (S.first A f) (S.first A f') S.positions u 0 S.H := by
  apply S.first_compare
  · intro t ht
    rw [add_zero]
    apply A.headFault_congr h.span ((h.visible u hu).searches t ht) he
    apply h.local_read _ _ he
    rw [show t-s = (t-u)+(u-s) by ring]
    exact (abs_add_le ..).trans ((add_le_add ht hu).trans (by omega))
  · intro i t j ht
    rw [add_zero,add_zero]
    exact ((S.band i).read_congr _ S.nonneg ((h.visible u hu).band i t ht) he j).symm

theorem secondary (h : S.Window A s k b) (H : S.MatchBounds A) (he : AgreesOn f f' k b)
    {u : ℤ} (hu : |u-s| ≤ 2*S.H) :
    (Secondary (S.terminal A) f u ↔ Secondary (S.terminal A) f' u) ∧
    (Secondary (S.terminal A) f u →
      (S.terminal A).evaluate f u = (S.terminal A).evaluate f' u) := by
  have h₀ : |u-u| ≤ 2*S.H := by simp;have := S.nonneg;omega
  have hv := (h.visible u hu).searches u h₀ 0 (by simpa using h.span)
  rw [add_zero] at hv
  refine ⟨secondary_congr H.bounds H.sweep hv (h.finish u hu) he ?_,
    secondary_read H.bounds H.sweep hv (h.finish u hu) he⟩
  have hh := (h.first he hu).eligibility u h₀
  rw [add_zero] at hh
  exact hh

theorem candidate (h : S.Window A s k b) (H : S.MatchBounds A) (he : AgreesOn f f' k b)
    {u : ℤ} (hu : |u-s| ≤ 2*S.H) : S.candidate A f u ↔ S.candidate A f' u := by
  obtain ⟨hsec,heval⟩ := h.secondary H he hu
  unfold Scheme.candidate
  rw [← hsec]
  by_cases hs : Secondary (S.terminal A) f u
  · have hcont := (h.first he hu).contact (S.C.placed_four S.move)
    change S.contact A f' (u+0) = (S.contact A f u).map _ at hcont
    simp only [add_zero,Prod.mk.eta] at hcont
    have hid : Option.map (fun q => q) (S.contact A f u) = S.contact A f u := by cases S.contact A f u <;> rfl
    rw [hid] at hcont
    have hd : S.deleted A f u ↔ S.deleted A f' u := by
      unfold deleted
      rw [hcont,heval hs]
      apply exists_congr
      intro l
      apply exists_congr
      intro t
      by_cases hc : S.contact A f u = some (l,t)
      · obtain ⟨hl,ht⟩ := selectedContact_some hc
        have hn := S.diameter _ hl _ ht.passes.offset
        rw [show l-u-(l-t)=t-u by ring] at hn
        have hv := h.visible u hu
        have ht' := hv.searches t (hn.trans (by have := S.nonneg;omega)) 0 (by simpa using h.span)
        rw [add_zero] at ht'
        have hη : A.η f t = A.η f' t := (A.searches.searches_congr ht' he).1
        rw [hη,A.headBase_congr he ht' (hv.aux_left t hn) (hv.aux_right t hn)]
      · simp [hc]
    rw [hd]
  · simp [hs]

theorem chart (h : S.Window A s k b) (H : S.MatchBounds A) (he : AgreesOn f f' k b) :
    S.Chart A f f' s 0 := by
  refine ⟨fun u hu => h.first he (hu.trans (by have := S.nonneg;omega)),?_,?_⟩
  · intro u hu
    rw [add_zero]
    exact h.candidate H he hu
  · intro u hu hcan
    simp only [secondaryRef,add_zero,(h.secondary H he hu).2 hcan.1]

end Window
end StarHeight.EarlyPlan.Scheme
