module

public import StarHeight.Selection
public import StarHeight.EpisodeContacts
public import StarHeight.EpisodeTerminalShift

/-! Only differences of two pairs of slots enter a head contact. -/

@[expose] public section

open OAI.GeneralizedStarHeight LocalMarkers StreamShift
open scoped Classical

namespace StarHeight.EpisodeCompetition
open EpisodeTerminal

variable {C D : Contest} {P : Finset ℤ} {s a k t H : ℤ}

structure Compare (C D : Contest) (P : Finset ℤ) (s a H : ℤ) : Prop where
  nonneg : 0 ≤ H
  diameter : ∀ i ∈ P, ∀ j ∈ P, |i-j| ≤ H
  eligibility : ∀ t, |t-s| ≤ 2*H → (C.eligible t ↔ D.eligible (t+a))
  allowed : C.offsetAllowed = D.offsetAllowed
  stable : ∀ k t, |t-s| ≤ 2*H → k-t ∈ P → (C.stable k t ↔ D.stable (k+a) (t+a))
  score : ∀ k t, |t-s| ≤ 2*H → k-t ∈ P → C.eligible t → C.score k t = D.score (k+a) (t+a)

namespace Compare

theorem close (h : Compare C D P s a H) (hk : k-s ∈ P)
    {l : ℤ} (hl : Nearby P k l) (ht : l-t ∈ P) : |t-s| ≤ 2*H := by
  obtain ⟨p,hp,q,hq,he⟩ := hl
  have := abs_le.mp (h.diameter _ hk _ ht)
  have := abs_le.mp (h.diameter _ hp _ hq)
  exact abs_le.mpr ⟨by omega,by omega⟩

theorem passing (h : Compare C D P s a H) (hk : k-s ∈ P) {l : ℤ} (hl : Nearby P k l) :
    C.Passing P l t ↔ D.Passing P (l+a) (t+a) := by
  have off (t : ℤ) : l+a-(t+a) = l-t := by ring
  constructor
  · intro hp
    have ht := h.close hk hl hp.offset
    refine ⟨by rw [off];exact hp.offset, (h.eligibility _ ht).mp hp.eligible,?_,
      by rw [off,← h.allowed];exact hp.allowed,(h.stable _ _ ht hp.offset).mp hp.stable⟩
    intro u hu he
    obtain ⟨u,rfl⟩ := (Equiv.addRight a).surjective u
    change l+a-(u+a) ∈ P at hu
    rw [off] at hu
    exact congrArg (· + a) (hp.unique u hu ((h.eligibility u (h.close hk hl hu)).mpr he))
  · intro hp
    have ho : l-t ∈ P := (off t) ▸ hp.offset
    have ht := h.close hk hl ho
    refine ⟨ho,(h.eligibility _ ht).mpr hp.eligible,?_,
      by rw [h.allowed,← off];exact hp.allowed,(h.stable _ _ ht ho).mpr hp.stable⟩
    intro u hu he
    exact add_right_cancel (hp.unique (u+a) (by rw [off];exact hu)
      ((h.eligibility u (h.close hk hl hu)).mp he))

theorem selected (h : Compare C D P s a H) (hk : k-s ∈ P) :
    C.Selected P k t ↔ D.Selected P (k+a) (t+a) := by
  have self : Nearby P k k := ⟨_,hk,_,hk,by ring⟩
  have near (l : ℤ) : Nearby P (k+a) (l+a) ↔ Nearby P k l := by
    simp only [Nearby, add_sub_add_right_eq_sub]
  constructor
  · intro hp
    refine ⟨(h.passing hk self).mp hp.passes,?_⟩
    intro l u
    obtain ⟨l,rfl⟩ := (Equiv.addRight a).surjective l
    obtain ⟨u,rfl⟩ := (Equiv.addRight a).surjective u
    change Nearby P (k+a) (l+a) → u+a ≠ t+a → D.Passing P (l+a) (u+a) → _
    intro hl hne hpass
    have hnear := (near l).mp hl
    have hu := (h.passing hk hnear).mpr hpass
    have hh := hp.wins l u hnear (by omega) hu
    rw [h.score _ _ (h.close hk self hp.passes.offset) hp.passes.offset hp.passes.eligible,
      h.score _ _ (h.close hk hnear hu.offset) hu.offset hu.eligible] at hh
    exact hh
  · intro hp
    have hpass := (h.passing hk self).mpr hp.passes
    refine ⟨hpass,?_⟩
    intro l u hl hne hu
    rw [h.score _ _ (h.close hk self hpass.offset) hpass.offset hpass.eligible,
      h.score _ _ (h.close hk hl hu.offset) hu.offset hu.eligible]
    exact hp.wins (l+a) (u+a) ((near l).mpr hl) (by omega) ((h.passing hk hl).mp hu)

theorem contact (h : Compare C D P s a H) (hP : FourSumUnique P) :
    selectedContact P D (s+a) = (selectedContact P C s).map (fun q => (q.1+a,q.2+a)) := by
  have he := h.eligibility s (by simp; have := h.nonneg;omega)
  by_cases hs : C.eligible s
  · simp [selectedContact,hs,he.mp hs]
  cases hc : selectedContact P C s with
  | some q =>
    obtain ⟨hk,hq⟩ := selectedContact_some hc
    exact selectedContact_of_selected hP (mt he.mpr hs)
      (by simp only [add_sub_add_right_eq_sub];exact hk) ((h.selected hk).mp hq)
  | none =>
    cases hd : selectedContact P D (s+a) with
    | none => rfl
    | some q =>
      obtain ⟨hk,hq⟩ := selectedContact_some hd
      have hk' : q.1-a-s ∈ P := by rw [show q.1-a-s=q.1-(s+a) by ring];exact hk
      have hh := selectedContact_of_selected (h := q.2-a) hP hs hk'
        ((h.selected hk').mpr (by simpa only [sub_add_cancel] using hq))
      rw [hc] at hh
      contradiction

end Compare
end StarHeight.EpisodeCompetition
