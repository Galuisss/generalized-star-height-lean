module

public import StarHeight.PowersContacts
public import StarHeight.PowersFlow

@[expose] public section

namespace StarHeight.Powers

open OAI.GeneralizedStarHeight LocalMarkers WordIntervals

variable {α M : Type*} [Monoid M] [Finite M]
variable {C : Set (List α)} {L p m : ℕ} {f : ℤ → α} {left right : ℤ}

inductive Walk (B : Bounds C L p) (f : ℤ → α) (left right : ℤ)
    (S : BinarySumScheme M m) (T : FreeMonoid α →* M) :
    ℤ → State M → ℤ → State M → Prop where
  | refl (i : ℤ) (x : State M) : Walk B f left right S T i x i x
  | letter {a : ℤ} {x : State M} {i : ℤ} {y : State M}
      (prev : Walk B f left right S T a x i y)
      (hi : left ≤ i) (hi' : i < right)
      (ord : Mark.OrdinaryStep (C := C) (L := L) (p := p) (f := f) (left := left) (right := right) i) :
      Walk B f left right S T a x (i + 1)
        (RightRegular.action M (T (FreeMonoid.ofList [f i])) y)
  | core {a : ℤ} {x y : State M} (R : Mark C L f left right)
      (prev : Walk B f left right S T a x (R.coreLeft p) y) :
      Walk B f left right S T a x (R.coreRight p)
        (powerTransition S (monoidPeriod M) (T (FreeMonoid.ofList R.word)) (R.coreCopies B) y)

namespace Walk

variable {B : Bounds C L p} {S : BinarySumScheme M m} {T : FreeMonoid α →* M}

theorem ordered {a b : ℤ} {x y : State M} (W : Walk B f left right S T a x b y) : a ≤ b := by
  induction W with
  | refl => rfl
  | letter _ _ _ _ ih => omega
  | core R _ ih => exact ih.trans (Mark.core_pos B R).le

theorem follows {a b : ℤ} {x y z : State M} {U : ℤ → State M}
    (W : Walk B f left right S T a x b y) (F : Follows B f left right S T z U)
    (h : U a = x) : U b = y := by
  induction W with
  | refl => exact h
  | letter _ hi hi' hOrd ih => rw [F.letter _ hi hi' hOrd, ih]
  | core R _ ih => rw [F.core R, ih]

theorem of_follows {a b : ℤ} {x : State M} {U : ℤ → State M}
    (F : Follows B f left right S T x U) (ha : left ≤ a) (hab : a ≤ b) (hb : b ≤ right)
    (ba : Mark.Boundary (C := C) (L := L) (p := p) (f := f) (left := left) (right := right) a)
    (bb : Mark.Boundary (C := C) (L := L) (p := p) (f := f) (left := left) (right := right) b) :
    Walk B f left right S T a (U a) b (U b) := by
  let n := (b - a).toNat
  have hn : b = a + n := by dsimp [n]; omega
  rw [hn] at hb bb ⊢
  clear hn
  clear_value n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · simpa [h0] using Walk.refl (B := B) (f := f) (left := left) (right := right)
        (S := S) (T := T) a (U a)
    · by_cases he : ∃ R : Mark C L f left right, R.coreRight p = a + n
      · obtain ⟨R, hR⟩ := he
        have hle : a ≤ R.coreLeft p := (ba R).resolve_right (by omega)
        let k := (R.coreLeft p - a).toNat
        have hk : a + k = R.coreLeft p := by dsimp [k]; omega
        have hnk : k < n := by have := Mark.core_pos B R; omega
        have hbk : a + k ≤ right := by omega
        have hBa := Mark.boundary_coreLeft B R
        have W := ih k hnk (hk ▸ hBa) hbk
        rw [hk] at W
        have hU := F.core R
        have hw := Walk.core R W
        rw [← hU, hR] at hw
        exact hw
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
        have harg : a + (k + 1 : ℕ) = a + k + 1 := by omega
        rw [harg] at bb he
        have hord := Mark.ordinary_of_boundary_next bb he
        have W := ih k (Nat.lt_succ_self k) hord.boundary (by omega)
        have hw := Walk.letter W (ha.trans (by omega)) (by omega) hord
        have hU := F.letter (a + k) (by omega) (by omega) hord
        rw [← hU, ← harg] at hw
        exact hw


theorem count_mark {a b a' b' : ℤ} {g : ℤ → α} (D : WindowTranslation f g a b a' b')
    (R : Mark C L f a b) : (D.mark R).coreCopies B = R.coreCopies B := by
  have h₁ := (Mark.coreCopies_spec B (D.mark R)).1
  change (D.mark R).coreRight p - (D.mark R).coreLeft p =
    (R.word.length : ℤ) * ((D.mark R).coreCopies B : ℕ) at h₁
  rw [D.coreRight_mark B, D.coreLeft_mark B] at h₁
  have h₂ := (Mark.coreCopies_spec B R).1
  have he : (R.word.length : ℤ) * ((D.mark R).coreCopies B : ℕ) =
      (R.word.length : ℤ) * (R.coreCopies B : ℕ) := by omega
  have hp : (R.word.length : ℤ) ≠ 0 := by have := R.word_pos; omega
  exact_mod_cast mul_left_cancel₀ hp he

theorem translate {g : ℤ → α} {left' right' : ℤ} (D : WindowTranslation f g left right left' right')
    {a b : ℤ} {x y : State M} (W : Walk B f left right S T a x b y) :
    Walk B g left' right' S T (a + D.shift) x (b + D.shift) y := by
  induction W with
  | refl => exact .refl _ _
  | @letter i _ _ hi hi' hOrd ih =>
    have hOrd' : Mark.OrdinaryStep (C := C) (L := L) (p := p) (f := g)
        (left := left') (right := right') (i + D.shift) := by
      intro R
      let Q := D.symm.mark R
      have hQ := D.mark_symm_surjective R
      change D.mark Q = R at hQ
      rw [← hQ, D.coreLeft_mark B Q, D.coreRight_mark B Q]
      rcases hOrd Q with h | h
      · exact .inl (by omega)
      · exact .inr (by omega)
    have W := Walk.letter ih (by have := D.left_eq; omega) (by have := D.right_eq; omega) hOrd'
    rw [D.agrees i hi hi', show i + D.shift + 1 = i + 1 + D.shift by omega] at W
    exact W
  | core R _ ih =>
    rw [← D.coreLeft_mark B R] at ih
    have W := Walk.core (D.mark R) ih
    rw [D.coreRight_mark B R, count_mark D R] at W
    exact W

end Walk

end StarHeight.Powers
