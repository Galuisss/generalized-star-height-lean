module

public import StarHeight.SlotLayout
public import StarHeight.EpisodeSparsity

/-! Selection at early cuts. A dense family needs priority comparisons only
against eligible origins using the same offset. -/

@[expose] public section

open OAI.GeneralizedStarHeight MarkerSearch
open scoped Classical
open Finset
namespace StarHeight.EpisodeCompetition

/-- Two different left margins suffice since a marked reference is used
only if there is already a witness in the original interval. -/
noncomputable def anchor (S : Set ℤ) (l r H s : ℤ) (b : Bool) :=
  search S (s + l - (if b then 4*H+1 else H)) (s+r+H)

theorem stable_anchor {S : Set ℤ} {l r H d s : ℤ}
    (hS : Separated S d) (hH : 0 ≤ H) (hd : 5*H+1 < d)
    (h : ∃ m ∈ S, s+l ≤ m ∧ m ≤ s+r) :
    ∃ b z, ∀ t, |t-s| ≤ H → anchor S l r H t b = some z := by
  obtain ⟨m,hm,hml,hmr⟩ := h
  have left : ∃ b : Bool, ∀ y ∈ S, H < |y - (s+l-(if b then 4*H+1 else H))| := by
    by_contra! hh
    obtain ⟨x,hx,hx'⟩ := hh false
    obtain ⟨y,hy,hy'⟩ := hh true
    simp only [Bool.false_eq_true,↓reduceIte,abs_le] at hx' hy'
    have hxy : x ≠ y := by omega
    have := hS x hx y hy hxy
    exact (not_lt_of_ge this) (abs_lt.mpr ⟨by omega,by omega⟩)
  obtain ⟨b,hb⟩ := left
  let a := s+l-(if b then 4*H+1 else H)
  have ha : a ≤ m := by dsimp [a];split <;> omega
  rcases search_some_or_none S a (s+r) with h|⟨z,hz,hz'⟩
  · exact (h m hm ha hmr).elim
  refine ⟨b,z,fun t ht => search_some.mpr ⟨?_,by have := abs_le.mp ht;omega⟩⟩
  rw [show t+l-(if b then 4*H+1 else H) = a+(t-s) by unfold a;ring]
  exact (firstAfter_shift hH ht hb).mpr hz

variable {E : Type*} [Fintype E] {K r : ℕ} (C : Compact E K r)
    (a : E × Priority K r → ℤ)

/-- Compare only the bits assigned to a slot. -/
noncomputable def Compact.orderAt (p : ℤ) : Priority K r :=
  if h : ∃ i, C.place a i = p then h.choose.2 else fun _ => none

theorem Compact.orderAt_place (i : E × Priority K r) :
    C.orderAt a (C.place a i) = i.2 := by
  have hi : ∃ j, C.place a j = C.place a i := ⟨i,rfl⟩
  rw [orderAt,dite_eq_left hi,C.place_injective a hi.choose_spec]

noncomputable def Compact.scored (eligible allowed : ℤ → Prop) (ref : ℤ → ℤ → ℤ) : Contest :=
  ⟨eligible,allowed,fun _ _ => True,
    fun k s => score (C.orderAt a (k-s)) (ref (k-s) s - s)⟩

theorem Compact.selection (eligible allowed : ℤ → Prop) (ref : ℤ → ℤ → ℤ)
    (other : Contest) (s z : ℤ) (copies : Finset E) (D : Finset ℤ)
    (hs : eligible s) (ho : ¬other.eligible s)
    (hdis : ∀ p, allowed p → ¬other.offsetAllowed p)
    (hcount : D.card ≤ K)
    (hclose : ∀ t, t ≠ s → other.eligible t ∨ eligible t →
      ∀ p ∈ C.slots a, ∀ i ∈ C.slots a, ∀ j ∈ C.slots a, ∀ k ∈ C.slots a,
        t-s = p+i-j-k → t-s ∈ D)
    (hgood : ∀ i ∈ copies, ∀ π, allowed (C.place a (i,π)))
    (href : ∀ i ∈ copies, ∀ π, ∀ t, eligible t → (t = s ∨ (t-s ∈ D ∧ ∃ l ∈ C.slots a, ∃ u ∈ C.slots a, t-s = l-u)) →
      ref (C.place a (i,π)) t = z) :
    ∃ π : Priority K r, let Q := copies.image (fun i => C.place a (i,π));
                       Q.card = copies.card ∧
                       (Q.filter fun p => ¬ SecondSurvives other (C.scored a eligible allowed ref)
                         (C.slots a) (s+p) s).card ≤ 3*K := by
  let J := C.scored a eligible allowed ref
  let P := C.slots a
  let D' := D.filter (fun δ => δ ≠ 0 ∧ ∃ i ∈ P, ∃ j ∈ P, δ = i-j)
  have hsep (δ) (h : δ ∈ D') :
      (z-s-δ) % (2^r : ℤ) ≠ (z-s) % (2^r : ℤ) := by
    obtain ⟨_,hne,i,hi,j,hj,rfl⟩ := Finset.mem_filter.mp h
    intro he
    have hδ := (Int.ModEq.refl (z-s)).sub (show z-s-(i-j) ≡ z-s [ZMOD (2:ℤ)^r] from he)
    have hij : i ≡ j [ZMOD (2:ℤ)^r] := by
      convert hδ.add_right j using 1 <;> ring
    exact hne (sub_eq_zero.mpr (C.separates a hi hj hij))
  obtain ⟨π,hπ⟩ := priority_exists D' ((card_filter_le _ _).trans hcount) _ hsep
  let Q := copies.image (fun i => C.place a (i,π))
  have hsub : Q ⊆ P := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact Set.mem_toFinset.mpr ⟨_,rfl⟩
  refine ⟨π,Finset.card_image_of_injective _ (fun _ _ h =>
    congrArg Prod.fst (C.place_injective a h)),?_⟩
  apply le_trans _ (Nat.mul_le_mul_left 3 hcount)
  apply card_lost_second other J P Q D (C.placed_four a) hsub hs ho hdis _ hclose
  · intro p hp k t hkt ht hpass he
    obtain ⟨l,hl,u,hu,hlu⟩ := hkt
    have hδ : t-s = l-u := by omega
    have hd := hclose t ht (Or.inr hpass.eligible) p (hsub hp) l hl u hu p (hsub hp) (by omega)
    have hn : t-s ∈ D' := mem_filter.mpr ⟨hd,by omega,l,hl,u,hu,hδ⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    change score _ _ < score _ _
    simp only [add_sub_cancel_left,he,C.orderAt_place,
      href i hi π s hs (Or.inl rfl),href i hi π t hpass.eligible (Or.inr ⟨hd,l,hl,u,hu,hδ⟩)]
    simpa only [show z-s-(t-s) = z-t by ring] using hπ _ hn
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact ⟨hgood i hi π,trivial⟩

end StarHeight.EpisodeCompetition
