module

public import StarHeight.EarlyChoice

/-! An eligible start retains every required certificate, even after losing
up to K additional copies to the tests separating early and deep cuts. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Scheme
open EpisodeCompetition EpisodeTerminal EarlyEnds
open OAI.GeneralizedStarHeight LocalMarkers SplitMetadata
open scoped Classical

variable {α W M : Type*} [AddCommGroup W] [Fintype M] {g K r : ℕ}
  (S : Scheme α M g K r) (A : Parameters α W) (f : ℤ → α)

noncomputable def copies (b : Bool) (a : Key M g) (i : Fin 3) (j : Bool) (K : ℕ) :
    Finset (Label M g K) :=
  Finset.univ.image (fun n => (b,a,i,j,n))

omit [Fintype M] in
theorem copies_card (b : Bool) (a : Key M g) (i : Fin 3) (j : Bool) (K : ℕ) :
    (copies b a i j K).card = 4*K+1 := by
  rw [copies,Finset.card_image_of_injective _ (by intro x y h;simpa using h)]
  simp

def hasKey (a : Key M g) (p : ℤ) : Prop := ∃ hp, (S.label p hp).2.1 = a

private theorem choose_survivor (Q : Finset ℤ) (accept reject : ℤ → Prop)
    (hQ : Q.card = 4*K+1)
    (h₁ : (Q.filter fun p => ¬ accept p).card ≤ 3*K)
    (h₂ : (Q.filter reject).card ≤ K) :
    ∃ p ∈ Q, accept p ∧ ¬ reject p := by
  by_contra! hn
  have h : Q ⊆ (Q.filter fun p => ¬ accept p) ∪ (Q.filter reject) := by
    intro p hp
    by_cases he : accept p
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,hn p hp he⟩)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,he⟩)
  have := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  omega

theorem cover_family (s : ℤ) (a : Key M g) (reject : ℤ → Prop)
    (b : Bool) (i : Fin 3) (j : Bool) (z : ℤ)
    (ok : ℤ → Prop) (ref : ℤ → ℤ → ℤ) (other : Contest)
    (hs : ok s) (ho : ¬other.eligible s)
    (hother : other.offsetAllowed = S.allowed (!b))
    (hclose : ∀ t, other.eligible t ∨ ok t → S.eligible A f t)
    (hcount : (S.rivals A f s).card ≤ K)
    (hstable : ∀ n π t, ok t → |t-s| ≤ S.H → ref (S.position ((b,a,i,j,n),π)) t = z)
    (hreject : ∀ Q : Finset ℤ, (∀ p ∈ Q, S.hasKey a p) → (Q.filter reject).card ≤ K) :
    ∃ p, S.hasKey a p ∧ ¬reject p ∧
      SecondSurvives other (S.C.scored S.move ok (S.allowed b) ref) S.positions (s+p) s := by
  obtain ⟨π,hcard,hloss⟩ := S.C.selection S.move ok (S.allowed b) ref other s z
    (copies b a i j K) (S.rivals A f s) hs ho (by rw [hother];exact S.disjoint b) hcount
    (fun t _ he _ hp _ hi _ hj _ hk h => S.rival_mem A f (hclose t he) hp hj hi hk h)
    (by
      intro x hx π
      obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨S.mem _,congrArg Prod.fst (S.label_pos ((b,a,i,j,n),π))⟩)
    (by
      intro x hx π t ht hd
      obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hx
      apply hstable n π t ht
      rcases hd with rfl|⟨_,l,hl,u,hu,he⟩
      · simpa only [sub_self,abs_zero] using S.nonneg
      · rw [he];exact S.diameter l hl u hu)
  let Q := (copies b a i j K).image (fun x => S.position (x,π))
  have hh : ∀ p ∈ Q, S.hasKey a p := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨S.mem _,by rw [S.label_pos]⟩
  obtain ⟨p,hp,hacc,hrej⟩ := choose_survivor Q
    (fun p => SecondSurvives other (S.C.scored S.move ok (S.allowed b) ref) S.positions (s+p) s)
    reject (hcard.trans (copies_card ..)) hloss (hreject Q hh)
  exact ⟨p,hh p hp,hrej,hacc⟩

theorem cover (s : ℤ) (a : Key M g) (reject : ℤ → Prop)
    (hs : S.eligible A f s) (hcount : (S.rivals A f s).card ≤ K)
    (hw : A.headFault f s → ∃ i, (S.band i).Hit f s)
    (hgap : ∀ i, 5*S.H+1 < (S.band i).d)
    (hW : (A.searches.B - 1) * A.searches.S ≤ 2 * A.searches.d)
    (hover : (A.searches.d:ℤ)^2 + S.H ≤ A.searches.K)
    (hreject : ∀ Q : Finset ℤ, (∀ p ∈ Q, S.hasKey a p) → (Q.filter reject).card ≤ K) :
    ∃ p, S.hasKey a p ∧ ¬reject p ∧ S.accepts A f (s+p) s := by
  rcases hs with hs|hs
  · obtain ⟨i,hi⟩ := hw hs
    obtain ⟨j,z,hz⟩ := (S.band i).stable S.H S.nonneg (hgap i) hi
    obtain ⟨p,hp,hrej,hacc⟩ := S.cover_family A f s a reject false i j z
      (A.headFault f) (S.reference f) (S.second A f) hs
      (fun hc => hc.1.2 hs) rfl (fun _ h => h.symm) hcount
      (by
        intro n π t _ ht
        rw [reference,dite_eq_left (S.mem _),S.label_pos]
        exact hz t ht) hreject
    exact ⟨p,hp,hrej,.inl ⟨hacc.selected,hacc.no_other⟩⟩
  · obtain ⟨_,q,_,_,_,_,_,hd,_⟩ := secondary_anchor (A := S.terminal A) hW hs.1
    obtain ⟨p,hp,hrej,hacc⟩ := S.cover_family A f s a reject true 0 false q
      (S.candidate A f) (S.secondaryRef A f) (S.first A f) hs hs.1.2 rfl
      (fun _ h => h) hcount (by
        intro n π t ht hts
        have he : (((S.terminal A).searches.d:ℤ)^2 ≤
            (S.terminal A).searches.K - |(S.terminal A).center s - (S.terminal A).center t|) := by
          change (A.searches.d:ℤ)^2 ≤ A.searches.K - |A.center s - A.center t|
          rw [show A.center s - A.center t = -(t-s) by unfold Parameters.center;ring,abs_neg]
          omega
        rw [secondaryRef,← secondary_same (A := S.terminal A) hW hs.1 ht.1 he,hd]
        rfl) hreject
    exact ⟨p,hp,hrej,.inr hacc⟩

end StarHeight.EarlyPlan.Scheme
