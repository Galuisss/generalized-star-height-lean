module

public import StarHeight.EarlyChoice

/-! Transfer both selections using only eligibility flags, first-family
ranks and second-family disagreement residues on bounded displacements. -/

@[expose] public section
namespace StarHeight.EpisodeCompetition
open scoped Classical

variable {C D : Contest} {P : Finset ℤ} {s a k t H : ℤ}

theorem Compare.no_other (h : Compare C D P s a H) (hk : k-s ∈ P) :
    (∀ u, k-u ∈ P → ¬C.eligible u) ↔ (∀ u, k+a-u ∈ P → ¬D.eligible u) := by
  have self : Nearby P k k := ⟨_,hk,_,hk,by ring⟩
  constructor
  · intro he u
    obtain ⟨u,rfl⟩ := (Equiv.addRight a).surjective u
    change k+a-(u+a) ∈ P → ¬ D.eligible (u+a)
    rw [add_sub_add_right_eq_sub]
    exact fun hu => mt (h.eligibility u (h.close hk self hu)).mpr (he u hu)
  · intro he u hu
    exact mt (h.eligibility u (h.close hk self hu)).mp
      (he (u+a) (by rwa [add_sub_add_right_eq_sub]))

theorem Compare.common
    (h : ∀ s', |s'-s| ≤ H → Compare C D P s' a H)
    (hn : 0 ≤ H) (hk : k-s ∈ P) :
    (∀ l u, Nearby P k l → C.Selected P l u → l-t ∈ P) ↔
    (∀ l u, Nearby P (k+a) l → D.Selected P l u → l-(t+a) ∈ P) := by
  have hd := (h s (by simpa using hn)).diameter
  have he (l u : ℤ) (hl : Nearby P k l) :
      C.Selected P l u ↔ D.Selected P (l+a) (u+a) := by
    obtain ⟨i,hi,j,hj,he⟩ := hl
    exact (h (s+(i-j)) (by simpa using hd i hi j hj)).selected
      (by rw [show l-(s+(i-j)) = k-s by omega];exact hk)
  constructor
  · intro hh l u
    obtain ⟨l,rfl⟩ := (Equiv.addRight a).surjective l
    obtain ⟨u,rfl⟩ := (Equiv.addRight a).surjective u
    change Nearby P (k+a) (l+a) → D.Selected P (l+a) (u+a) → l+a-(t+a) ∈ P
    simp only [Nearby,add_sub_add_right_eq_sub]
    exact fun hl hu => hh l u hl ((he l u hl).mpr hu)
  · intro hh l u hl hu
    have := hh (l+a) (u+a) (by simpa only [Nearby,add_sub_add_right_eq_sub] using hl)
      ((he l u hl).mp hu)
    rwa [add_sub_add_right_eq_sub] at this

theorem shift_score {K r : ℕ} (π : Priority K r) {x y : ℤ}
    (h : x % (2:ℤ)^r = y % (2:ℤ)^r) : score π x = score π y := by
  unfold score
  split_ifs with h₁ h₂ h₂ <;> first | rfl | (simp only [bit,h] at h₁ h₂; contradiction)

end StarHeight.EpisodeCompetition

namespace StarHeight.EarlyPlan.Scheme
open EpisodeCompetition EpisodeTerminal
variable {α W M : Type*} [AddCommGroup W] [Fintype M] {g K r : ℕ}
  {S : Scheme α M g K r} {A : Parameters α W} {f f' : ℤ → α} {s a k t : ℤ}

structure Chart (S : Scheme α M g K r) (A : Parameters α W)
    (f f' : ℤ → α) (s a : ℤ) : Prop where
  first_match : ∀ u, |u-s| ≤ S.H →
    Compare (S.first A f) (S.first A f') S.positions u a S.H
  second_match : ∀ u, |u-s| ≤ 2*S.H → (S.candidate A f u ↔ S.candidate A f' (u+a))
  residue : ∀ u, |u-s| ≤ 2*S.H → S.candidate A f u →
    (S.secondaryRef A f 0 u-u) % (2:ℤ)^r =
      (S.secondaryRef A f' 0 (u+a)-(u+a)) % (2:ℤ)^r

theorem Chart.compare (h : S.Chart A f f' s a) :
    Compare (S.second A f) (S.second A f') S.positions s a S.H := by
  refine ⟨S.nonneg,S.diameter,h.second_match,rfl,fun _ _ _ _ => Iff.rfl,?_⟩
  intro k u hu _ he
  simp only [second,Compact.scored,add_sub_add_right_eq_sub]
  exact shift_score _ (h.residue u hu he)

theorem Chart.accepts (h : S.Chart A f f' s a) (hk : k-s ∈ S.positions) :
    S.accepts A f k t ↔ S.accepts A f' (k+a) (t+a) := by
  have hfirst := h.first_match s (by simpa using S.nonneg)
  have hsecond := h.compare
  have hnear := Compare.common (t := t) h.first_match S.nonneg hk
  constructor
  · rintro (h|h)
    · exact .inl ⟨(hfirst.selected hk).mp h.selected,(hsecond.no_other hk).mp h.no_other⟩
    exact .inr ⟨(hsecond.selected hk).mp h.selected,(hfirst.no_other hk).mp h.no_other,
      hnear.mp h.common_origin⟩
  · rintro (h|h)
    · exact .inl ⟨(hfirst.selected hk).mpr h.selected,(hsecond.no_other hk).mpr h.no_other⟩
    exact .inr ⟨(hsecond.selected hk).mpr h.selected,(hfirst.no_other hk).mpr h.no_other,
      hnear.mpr h.common_origin⟩

end StarHeight.EarlyPlan.Scheme
