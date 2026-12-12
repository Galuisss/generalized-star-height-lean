module

public import StarHeight.EarlyPlan

/-! Selection in both families. The secondary reference is the first
disagreement itself. Overlap of terminal seeds fixes its absolute value. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Scheme
open EpisodeCompetition EpisodeTerminal EarlyEnds
open OAI.GeneralizedStarHeight LocalMarkers SplitMetadata
open scoped Classical

variable {α W M : Type*} [AddCommGroup W] [Fintype M] {g K r : ℕ}
  (S : Scheme α M g K r) (A : Parameters α W) (f : ℤ → α)

def deleted (s : ℤ) : Prop :=
  ∃ k t m q, S.contact A f s = some (k,t) ∧ A.η f t = some m ∧
    ((S.terminal A).evaluate f s).disagreement = some q ∧
    A.scale.restartLength - 19*A.scale.width ≤ q-A.headBase f t

def candidate (s : ℤ) : Prop :=
  Secondary (S.terminal A) f s ∧ ¬S.deleted A f s

noncomputable def secondaryRef (_ : ℤ) (t : ℤ) : ℤ :=
  ((S.terminal A).evaluate f t).disagreement.getD t

noncomputable def second :=
  S.C.scored S.move (S.candidate A f) (S.allowed true) (S.secondaryRef A f)

def accepts (k t : ℤ) : Prop :=
  FirstSurvives (S.first A f) (S.second A f) S.positions k t ∨
  SecondSurvives (S.first A f) (S.second A f) S.positions k t

def eligible (s : ℤ) : Prop := A.headFault f s ∨ S.candidate A f s

theorem accepts_offset {k t : ℤ} (h : S.accepts A f k t) : k-t ∈ S.positions := by
  rcases h with h|h <;> exact h.selected.passes.offset

theorem accepts_eligible {k t : ℤ} (h : S.accepts A f k t) : S.eligible A f t := by
  rcases h with h|h
  · exact .inl h.selected.passes.eligible
  · exact .inr h.selected.passes.eligible

theorem true_origin {s k t : ℤ} (h : S.accepts A f k t) (hp : k-s ∈ S.positions)
    (hs : S.eligible A f s) : s = t := by
  rcases h with h|h <;> exact h.true_origin hp hs

theorem contact_pair {s k t : ℤ} (h : S.accepts A f k t) (hp : k-s ∈ S.positions)
    (hs : ¬ S.eligible A f s) {l u : ℤ} (hc : S.contact A f s = some (l,u)) :
    k = l ∧ t = u := by
  obtain ⟨hl,hu⟩ := selectedContact_some hc
  have hP := S.C.placed_four S.move
  rcases h with h|h
  · exact Contest.selected_unique_at_ineligible hP (fun ha => hs (.inl ha)) hp hl h.selected hu
  exact (second_family_excluded_by_contact hP (fun ha => hs (.inr ha)) hp hl hu h).elim

theorem no_contact_pair {s k t : ℤ} (h : S.accepts A f k t) (hp : k-s ∈ S.positions)
    (hs : ¬ S.eligible A f s) (hc : S.contact A f s = none) :
    SecondSurvives (S.first A f) (S.second A f) S.positions k t := by
  rcases h with h|h
  · have he := selectedContact_of_selected (S.C.placed_four S.move)
      (fun ha => hs (.inl ha)) hp h.selected
    rw [contact,positions] at hc
    rw [hc] at he
    contradiction
  exact h

theorem no_contact_unique {s k t l u : ℤ} (h : S.accepts A f k t) (hp : k-s ∈ S.positions)
    (h' : S.accepts A f l u) (hp' : l-s ∈ S.positions)
    (hs : ¬ S.eligible A f s) (hc : S.contact A f s = none) :
    k = l ∧ t = u := by
  exact Contest.selected_unique_at_ineligible (S.C.placed_four S.move)
    (fun ha => hs (.inr ha)) hp hp' (S.no_contact_pair A f h hp hs hc).selected
    (S.no_contact_pair A f h' hp' hs hc).selected

noncomputable def displacements : Finset ℤ :=
  (Finset.Icc (-(2*S.H)) (2*S.H)).filter (fun x =>
    ∃ i ∈ S.positions, ∃ j ∈ S.positions, ∃ k ∈ S.positions, ∃ l ∈ S.positions,
      x = i-j+(k-l))

theorem displacement_mem {i j k l : ℤ} (hi : i ∈ S.positions) (hj : j ∈ S.positions)
    (hk : k ∈ S.positions) (hl : l ∈ S.positions) : i+k-j-l ∈ S.displacements := by
  have := abs_le.mp (S.diameter _ hi _ hj)
  have := abs_le.mp (S.diameter _ hk _ hl)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
    _,hi,_,hj,_,hk,_,hl,by ring⟩

theorem displacement_le {x : ℤ} (hx : x ∈ S.displacements) : |x| ≤ 2*S.H :=
  abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1)

theorem displacement_mod {x y : ℤ} (hx : x ∈ S.displacements) (hy : y ∈ S.displacements)
    (hne : x ≠ y) : x % (2:ℤ)^r ≠ y % (2:ℤ)^r := by
  obtain ⟨_,_,hi,_,hj,_,hk,_,hl,rfl⟩ := Finset.mem_filter.mp hx
  obtain ⟨_,_,hi',_,hj',_,hk',_,hl',rfl⟩ := Finset.mem_filter.mp hy
  exact fun he => hne (S.C.double_difference S.move hi hj hk hl hi' hj' hk' hl' he)

noncomputable def rivals (s : ℤ) : Finset ℤ :=
  S.displacements.filter fun i => S.eligible A f (s+i)

theorem rival_mem {s t : ℤ} (h : S.eligible A f t)
    {i j k l : ℤ} (hi : i ∈ S.positions) (hj : j ∈ S.positions)
    (hk : k ∈ S.positions) (hl : l ∈ S.positions) (he : t-s = i+k-j-l) :
    t-s ∈ S.rivals A f s :=
  Finset.mem_filter.mpr ⟨he.symm ▸ S.displacement_mem hi hj hk hl,by simpa⟩

theorem sparse (s : ℤ) (H : (S.terminal A).Bounds) (C K₀ : ℕ) (hK : K₀+8+4*C ≤ K)
    (hmod : A.searches.B = (2:ℤ)^r) (hspan : 0 ≤ A.span)
    (hsl : 4*S.H + 2*A.span < A.searches.S)
    (hsweep : 4*S.H + (A.searches.B-1)*A.searches.S + 2*A.span < A.searches.d)
    (hover : (A.searches.d : ℤ)^2 + 4*S.H ≤ A.searches.K)
    (hrange : 4*S.H + 2*A.normalizationBound + 2*(A.span + A.normalizationBound) < A.scale.stride)
    (hN : A.scale.width ∣ A.scale.restartLength)
    (hnorm : ∀ v s, A.scale.modulus ∣ A.normalize v s - s)
    (hclock : ∀ q, (S.displacements.filter fun i =>
      A.clock (q - ((s+i) + A.lag)) ∈ A.badClock).card ≤ C)
    (hlocal : (S.displacements.filter fun i => A.localFault f ((s+i) + A.lag)).card ≤ K₀) :
    (S.rivals A f s).card ≤ K := by
  have h := terminal_sparsity (S.terminal A) H f S.displacements s id (2*S.H) C K₀
    (by have := S.nonneg;omega) hspan (fun _ hi => S.displacement_le hi)
    (by
      change ∀ i ∈ S.displacements, ∀ j ∈ S.displacements, i ≠ j → i % A.searches.B ≠ j % A.searches.B
      rw [hmod]
      exact fun _ hi _ hj => S.displacement_mod hi hj)
    (by rw [show (2:ℤ)*(2*S.H) = 4*S.H by ring];exact hsl)
    (by rw [show (2:ℤ)*(2*S.H) = 4*S.H by ring];exact hsweep)
    (by rw [show (2:ℤ)*(2*S.H) = 4*S.H by ring];exact hover)
    (by rw [show (2:ℤ)*(2*S.H) = 4*S.H by ring];exact hrange)
    hN hnorm hclock hlocal
  refine (Finset.card_le_card ?_).trans (h.trans hK)
  intro i hi
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi,he.imp id (fun he => he.1.1)⟩

end StarHeight.EarlyPlan.Scheme
