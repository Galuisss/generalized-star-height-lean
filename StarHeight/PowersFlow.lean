module

public import StarHeight.PowersClipping
public import StarHeight.PowersAction

@[expose] public section

namespace StarHeight.Powers

open OAI.GeneralizedStarHeight LocalMarkers WordIntervals PeriodicTemplates

variable {α M : Type*} [Monoid M] [Finite M]
variable {C : Set (List α)} {L p m : ℕ} {f : ℤ → α} {left right : ℤ}
variable (B : Bounds C L p)

namespace Mark

theorem eq_of_coreRight (B : Bounds C L p) {R Q : Mark C L f left right}
    (h : R.coreRight p = Q.coreRight p) : R = Q := by
  rcases lt_trichotomy R.start Q.start with h₀ | h₀ | h₀
  · have h₁ := core_disjoint B h₀
    have h₂ := core_pos B Q
    omega
  · exact eq_of_start B h₀
  · have h₁ := core_disjoint B h₀
    have h₂ := core_pos B R
    omega

/-- The number of complete copies in the aligned core. -/
noncomputable def coreCopies (B : Bounds C L p) (R : Mark C L f left right) : ℕ :=
  Classical.choose (core_wordPower B R)

theorem coreCopies_spec (B : Bounds C L p) (R : Mark C L f left right) :
    R.coreRight p - R.coreLeft p = (R.word.length : ℤ) * R.coreCopies B ∧
      piece f (R.coreLeft p) (R.coreRight p) = wordPower R.word (R.coreCopies B) :=
  Classical.choose_spec (core_wordPower B R)

theorem coreCopies_lower (B : Bounds C L p) (R : Mark C L f left right) (τ : ℕ)
    (hτ : (p : ℤ) * τ + 4 * ((p : ℤ) * p) ≤ L) : τ ≤ R.coreCopies B := by
  have hR := coreRight_range B R
  have hL := coreLeft_range B R
  have hl := R.long
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast B.pos
  have hpp : (p : ℤ) ≤ (p : ℤ) * p := by nlinarith
  have he := (coreCopies_spec B R).1
  have hp' : (R.word.length : ℤ) ≤ p := by exact_mod_cast B.length_le R.word R.word_mem
  by_contra! hn
  have hlt : (p : ℤ) * (R.coreCopies B : ℤ) < p * τ := by gcongr
  have hle : (R.word.length : ℤ) * (R.coreCopies B : ℤ) ≤ p * (R.coreCopies B : ℤ) := by gcongr
  omega

/-- A position not strictly inside any core. -/
def Boundary (x : ℤ) : Prop :=
  ∀ R : Mark C L f left right, x ≤ R.coreLeft p ∨ R.coreRight p ≤ x

theorem boundary_left (B : Bounds C L p) : Boundary (C := C) (L := L) (f := f)
    (left := left) (right := right) (p := p) left := by
  intro R
  exact .inl (R.start_le.trans (coreLeft_range B R).1)

theorem boundary_right (B : Bounds C L p) : Boundary (C := C) (L := L) (f := f)
    (left := left) (right := right) (p := p) right := by
  intro R
  exact .inr ((coreRight_range B R).1.trans R.stop_le)

theorem boundary_coreLeft (B : Bounds C L p) (R : Mark C L f left right) :
    Boundary (p := p) (C := C) (L := L) (f := f) (left := left) (right := right) (R.coreLeft p) := by
  intro Q
  rcases lt_trichotomy R.start Q.start with h | h | h
  · exact .inl ((core_pos B R).le.trans (core_disjoint B h))
  · exact .inl (le_of_eq (congrArg (coreLeft · p) (eq_of_start B h)))
  · exact .inr (core_disjoint B h)

end Mark

private theorem coreIndex_lt (B : Bounds C L p) {n : ℕ} (R : Mark C L f left right)
    (hR : R.coreRight p = left + n) : (R.coreLeft p - left).toNat < n := by
  have h₁ := Mark.core_pos B R
  have h₂ := (Mark.coreLeft_range B R).1
  have h₃ := R.start_le
  omega

/-- Scan the word, updating by a complete core when its right end is reached.
Values inside a core are irrelevant to all subsequent positions. -/
noncomputable def scan (B : Bounds C L p) (f : ℤ → α) (left right : ℤ) (S : BinarySumScheme M m) (T : FreeMonoid α →* M)
    (x : State M) (n : ℕ) : State M :=
  open Classical in
  if h : ∃ R : Mark C L f left right, R.coreRight p = left + n then
    let R := Classical.choose h
    powerTransition S (monoidPeriod M) (T (FreeMonoid.ofList R.word)) (R.coreCopies B)
      (scan B f left right S T x (R.coreLeft p - left).toNat)
  else
    match n with
    | 0 => x
    | k + 1 => RightRegular.action M (T (FreeMonoid.ofList [f (left + k)])) (scan B f left right S T x k)
termination_by n
decreasing_by
  all_goals first | exact coreIndex_lt B _ (Classical.choose_spec h) | exact Nat.lt_succ_self _

@[simp] theorem scan_zero (S : BinarySumScheme M m) (T : FreeMonoid α →* M) (x : State M) :
    scan B f left right S T x 0 = x := by
  rw [scan]
  apply dite_eq_right
  rintro ⟨R, hR⟩
  have := Mark.core_pos B R
  have := (Mark.coreLeft_range B R).1
  have := R.start_le
  omega

theorem scan_of_core (S : BinarySumScheme M m) (T : FreeMonoid α →* M) (x : State M)
    {n : ℕ} (R : Mark C L f left right) (hR : R.coreRight p = left + n) :
    scan B f left right S T x n = powerTransition S (monoidPeriod M) (T (FreeMonoid.ofList R.word)) (R.coreCopies B)
      (scan B f left right S T x (R.coreLeft p - left).toNat) := by
  classical
  have he : ∃ R : Mark C L f left right, R.coreRight p = left + n := ⟨R, hR⟩
  rw [scan, dite_eq_left he]
  have h' := Classical.choose_spec he
  have heq := Mark.eq_of_coreRight B (h'.trans hR.symm)
  simp only [heq]

theorem scan_of_letter (S : BinarySumScheme M m) (T : FreeMonoid α →* M) (x : State M) (n : ℕ)
    (h : ¬ ∃ R : Mark C L f left right, R.coreRight p = left + (n + 1 : ℕ)) :
    scan B f left right S T x (n + 1) =
      RightRegular.action M (T (FreeMonoid.ofList [f (left + n)])) (scan B f left right S T x n) := by
  classical
  rw [scan, dite_eq_right h]

omit [Finite M] in
private theorem product_core (T : FreeMonoid α →* M) (R : Mark C L f left right) :
    WordIntervals.product T f (R.coreLeft p) (R.coreRight p) =
      T (FreeMonoid.ofList R.word) ^ R.coreCopies B := by
  rw [WordIntervals.product, (Mark.coreCopies_spec B R).2]
  exact map_pow T _ _

omit [Finite M] in
private theorem product_next (T : FreeMonoid α →* M) (n : ℕ) :
    WordIntervals.product T f left (left + (n + 1 : ℕ)) =
      WordIntervals.product T f left (left + n) * T (FreeMonoid.ofList [f (left + n)]) := by
  rw [WordIntervals.product_append T (f := f) (s := left) (t := left + n)
    (u := left + (n + 1 : ℕ)) (by omega) (by omega)]
  congr 2
  have he : piece f (left + n) (left + (n + 1 : ℕ)) = [f (left + n)] := by
    have he : ((left + (n + 1 : ℕ)) - (left + n)).toNat = 1 := by omega
    rw [piece, he]
    simp [WordIntervals.segment, List.ofFn_succ]
  rw [WordIntervals.product, he]
  rfl

/-- The scan's linear part reads the original word. -/
theorem scan_affine (S : BinarySumScheme M m) (T : FreeMonoid α →* M) (x : State M)
    (hτ : (p : ℤ) * (monoidPeriod M : ℤ) + 4 * ((p : ℤ) * p) ≤ L) (n : ℕ) :
    scan B f left right S T x n =
      RightRegular.action M (WordIntervals.product T f left (left + n)) x + scan B f left right S T 0 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : ∃ R : Mark C L f left right, R.coreRight p = left + n
    · obtain ⟨R, hR⟩ := he
      let k := (R.coreLeft p - left).toNat
      have hk : left + k = R.coreLeft p := by
        have := (Mark.coreLeft_range B R).1
        have := R.start_le
        dsimp [k]
        omega
      have hseg := WordIntervals.product_append T (f := f)
        (s := left) (t := R.coreLeft p) (u := left + n) (by omega)
        (by rw [← hR]; exact (Mark.core_pos B R).le)
      rw [← hR, product_core B T R, hR, ← hk] at hseg
      have h₁ := ih k (coreIndex_lt B R hR)
      rw [scan_of_core B S T x R hR, scan_of_core B S T 0 R hR]
      change powerTransition S _ _ _ (scan B f left right S T x k) =
        RightRegular.action M (WordIntervals.product T f left (left + n)) x +
          powerTransition S _ _ _ (scan B f left right S T 0 k)
      have hpow := Mark.coreCopies_lower B R (monoidPeriod M) hτ
      rw [h₁, powerTransition_difference S _ hpow
        (RightRegular.action M (WordIntervals.product T f left (left + k)) x + scan B f left right S T 0 k),
        map_add, hseg, RightRegular.action_mul, LinearMap.comp_apply, add_assoc,
        powerTransition_difference S _ hpow (scan B f left right S T 0 k)]
    · cases n with
      | zero =>
        rw [scan_zero, scan_zero, add_zero]
        have hprod : WordIntervals.product T f left (left + (0 : ℕ)) = 1 := by
          simp only [WordIntervals.product, WordIntervals.piece, Nat.cast_zero, add_zero,
            sub_self, Int.toNat_zero, WordIntervals.segment, List.ofFn_zero]
          exact map_one T
        rw [hprod, RightRegular.action_one, LinearMap.id_apply]
      | succ n =>
        rw [scan_of_letter B S T x n he, scan_of_letter B S T 0 n he, ih n (by omega),
          product_next (left := left) (f := f) T n, RightRegular.action_mul, LinearMap.comp_apply,
          map_add]


namespace Mark

/-- No core contains the letter beginning at this position. -/
def OrdinaryStep (i : ℤ) : Prop :=
  ∀ R : Mark C L f left right, i < R.coreLeft p ∨ R.coreRight p ≤ i

theorem ordinary_of_boundary_next {i : ℤ}
    (hb : Boundary (C := C) (L := L) (p := p) (f := f) (left := left) (right := right) (i + 1))
    (he : ¬ ∃ R : Mark C L f left right, R.coreRight p = i + 1) :
    OrdinaryStep (C := C) (L := L) (p := p) (f := f) (left := left) (right := right) i := by
  intro R
  rcases hb R with h | h
  · exact .inl (by omega)
  · have hne : R.coreRight p ≠ i + 1 := fun hh => he ⟨R, hh⟩
    exact .inr (by omega)

theorem OrdinaryStep.boundary {i : ℤ}
    (h : OrdinaryStep (C := C) (L := L) (p := p) (f := f) (left := left) (right := right) i) :
    Boundary (C := C) (L := L) (p := p) (f := f) (left := left) (right := right) i :=
  fun R => (h R).imp le_of_lt id

theorem OrdinaryStep.not_core_end (B : Bounds C L p) {i : ℤ}
    (h : OrdinaryStep (C := C) (L := L) (p := p) (f := f) (left := left) (right := right) i) :
    ¬ ∃ R : Mark C L f left right, R.coreRight p = i + 1 := by
  rintro ⟨R, hR⟩
  have h' := core_pos B R
  rcases h R with h | h <;> omega

end Mark

/-- A complete state assignment on a word window. -/
structure Follows (B : Bounds C L p) (f : ℤ → α) (left right : ℤ)
    (S : BinarySumScheme M m) (T : FreeMonoid α →* M)
    (x : State M) (U : ℤ → State M) : Prop where
  at_start : U left = x
  core (R : Mark C L f left right) :
    U (R.coreRight p) = powerTransition S (monoidPeriod M) (T (FreeMonoid.ofList R.word))
      (R.coreCopies B) (U (R.coreLeft p))
  letter (i : ℤ) (hi : left ≤ i) (hi' : i < right)
      (h : Mark.OrdinaryStep (C := C) (L := L) (p := p) (f := f) (left := left) (right := right) i) :
    U (i + 1) = RightRegular.action M (T (FreeMonoid.ofList [f i])) (U i)

theorem scan_follows (S : BinarySumScheme M m) (T : FreeMonoid α →* M) (x : State M) :
    Follows B f left right S T x (fun i => scan B f left right S T x (i - left).toNat) := by
  constructor
  · simp
  · intro R
    have hR := Mark.core_pos B R
    have hL := (Mark.coreLeft_range B R).1
    have hf := R.start_le
    have he : R.coreRight p = left + ((R.coreRight p - left).toNat : ℕ) := by omega
    exact scan_of_core B S T x R he
  · intro i hi hi' h
    let n := (i - left).toNat
    have he : i = left + n := by dsimp [n]; omega
    have hn : (i + 1 - left).toNat = n + 1 := by dsimp [n]; omega
    have hn' : i + 1 = left + (n + 1 : ℕ) := by omega
    change scan B f left right S T x (i + 1 - left).toNat =
      RightRegular.action M (T (FreeMonoid.ofList [f i])) (scan B f left right S T x n)
    rw [hn]
    have noEnd := Mark.OrdinaryStep.not_core_end B h
    rw [hn'] at noEnd
    rw [scan_of_letter B S T x n noEnd, ← he]

theorem Follows.at_boundary {S : BinarySumScheme M m} {T : FreeMonoid α →* M} {x : State M}
    {U : ℤ → State M} (F : Follows B f left right S T x U)
    (n : ℕ) (hn : left + n ≤ right)
    (H : Mark.Boundary (C := C) (L := L) (p := p) (f := f) (left := left) (right := right)
      (left + n)) :
    U (left + n) = scan B f left right S T x n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : ∃ R : Mark C L f left right, R.coreRight p = left + n
    · obtain ⟨R, hR⟩ := he
      let k := (R.coreLeft p - left).toNat
      have hk : left + k = R.coreLeft p := by
        have := R.start_le
        have := (Mark.coreLeft_range B R).1
        dsimp [k]
        omega
      have hB := Mark.boundary_coreLeft B R
      have hz : left + k ≤ right := by
        have := R.stop_le
        have := (Mark.coreRight_range B R).1
        have := Mark.core_pos B R
        omega
      have hu := ih k (coreIndex_lt B R hR) hz (hk ▸ hB)
      rw [hk] at hu
      rw [← hR, F.core R, scan_of_core B S T x R hR]
      change _ = powerTransition S _ _ _ (scan B f left right S T x k)
      rw [hu]
    · cases n with
      | zero => simpa using F.at_start
      | succ n =>
        have harg : left + (n + 1 : ℕ) = left + n + 1 := by omega
        rw [harg] at H he
        have h := Mark.ordinary_of_boundary_next H he
        have hU := ih n (Nat.lt_succ_self _) (by omega) h.boundary
        have hstep := F.letter (left + n) (by omega) (by omega) h
        rw [← harg] at he
        rw [harg, hstep, hU, scan_of_letter B S T x n he]

end StarHeight.Powers
