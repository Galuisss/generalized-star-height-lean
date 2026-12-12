module

public import StarHeight.PowersFrame

@[expose] public section

namespace StarHeight.Powers
open OAI.GeneralizedStarHeight WordIntervals PeriodicTemplates
open scoped Computability

variable {α M : Type*} [Monoid M] [Finite M]
variable {C : Set (List α)} {L p m : ℕ} {f g : ℤ → α} {a b a' b' : ℤ}
variable (B : Bounds C L p) (S : BinarySumScheme M m) (T : FreeMonoid α →* M)

inductive Initial (p : ℕ) (f : ℤ → α) (a b : ℤ)
    (C : Set (List α)) (L : ℕ) (S : BinarySumScheme M m) (T : FreeMonoid α →* M) :
    Option (State M) → Option (Mark C L f a b) → ℤ → State M → Prop where
  | endpoint (x : State M) : Initial p f a b C L S T (some x) none a x
  | cut (R : Mark C L f a b) {q : ℕ} {y : State M}
      (at_start : R.start = a) (aligned : R.Aligned a)
      (copies : R.coreRight p - a = (R.word.length : ℤ) * q)
      (test : cutRight S (monoidPeriod M) (T (FreeMonoid.ofList R.word)) y q) :
    Initial p f a b C L S T none (some R) (R.coreRight p) y

inductive Final (p : ℕ) (f : ℤ → α) (a b : ℤ)
    (C : Set (List α)) (L : ℕ) (S : BinarySumScheme M m) :
    Option (State M) → Option (Mark C L f a b) → ℤ → State M → Prop where
  | endpoint (y : State M) : Final p f a b C L S (some y) none b y
  | cut (R : Mark C L f a b) {s : ℕ} {x : State M}
      (at_stop : R.stop = b) (aligned : R.Aligned b)
      (copies : b - R.coreLeft p = (R.word.length : ℤ) * s)
      (test : cutLeft S (monoidPeriod M) x s) :
    Final p f a b C L S none (some R) (R.coreLeft p) x

def Ordinary (f : ℤ → α) (a b : ℤ) (start stop : Option (State M)) : Prop :=
  ∃ i j : ℤ, ∃ x y : State M, ∃ R Q : Option (Mark C L f a b),
    Initial p f a b C L S T start R i x ∧ Final p f a b C L S stop Q j y ∧
    (∀ K, R = some K → Q ≠ some K) ∧ Walk B f a b S T i x j y

theorem Initial.translate (B : Bounds C L p) (D : WindowTranslation f g a b a' b') {start R i x}
    (I : Initial p f a b C L S T start R i x) :
    Initial p g a' b' C L S T start (R.map D.mark) (i + D.shift) x := by
  cases I with
  | endpoint x =>
    rw [D.left_eq]
    exact .endpoint x
  | cut R h₁ h₂ h₃ h₄ =>
    rename_i q
    have H₁ : (D.mark R).start = a' := by
      change R.start + D.shift = a'
      rw [h₁, D.left_eq]
    have H₂ := (D.aligned_mark_iff R a).mpr h₂
    rw [D.left_eq] at H₂
    have H₃ : (D.mark R).coreRight p - a' = ((D.mark R).word.length : ℤ) * (q : ℤ) := by
      change (D.mark R).coreRight p - a' = (R.word.length : ℤ) * (q : ℤ)
      rw [D.coreRight_mark B R, show R.coreRight p + D.shift - a' = R.coreRight p - a by
        have := D.left_eq; omega]
      exact h₃
    rw [← D.coreRight_mark B R]
    exact .cut (D.mark R) H₁ H₂ H₃ h₄

omit [Monoid M] [Finite M] in
theorem Final.translate (B : Bounds C L p) (D : WindowTranslation f g a b a' b') {stop Q j y}
    (I : Final p f a b C L S stop Q j y) :
    Final p g a' b' C L S stop (Q.map D.mark) (j + D.shift) y := by
  cases I with
  | endpoint y =>
    rw [D.right_eq]
    exact .endpoint y
  | cut R h₁ h₂ h₃ h₄ =>
    rename_i s
    have H₁ : (D.mark R).stop = b' := by
      change R.stop + D.shift = b'
      rw [h₁, D.right_eq]
    have H₂ := (D.aligned_mark_iff R b).mpr h₂
    rw [D.right_eq] at H₂
    have H₃ : b' - (D.mark R).coreLeft p = ((D.mark R).word.length : ℤ) * (s : ℤ) := by
      change b' - (D.mark R).coreLeft p = (R.word.length : ℤ) * (s : ℤ)
      rw [D.coreLeft_mark B R, show b' - (R.coreLeft p + D.shift) = b - R.coreLeft p by
        have := D.right_eq; omega]
      exact h₃
    rw [← D.coreLeft_mark B R]
    exact .cut (D.mark R) H₁ H₂ H₃ h₄

theorem Ordinary.translate (D : WindowTranslation f g a b a' b') {start stop}
    (I : Ordinary B S T f a b start stop) : Ordinary B S T g a' b' start stop := by
  obtain ⟨i, j, x, y, R, Q, hI, hF, hd, hW⟩ := I
  refine ⟨i + D.shift, j + D.shift, x, y, R.map D.mark, Q.map D.mark,
    Initial.translate S T B D hI, Final.translate S B D hF, ?_, hW.translate D⟩
  intro K hK hK'
  cases R <;> cases Q <;> simp only [Option.map_none, Option.map_some, Option.some.injEq,
    reduceCtorEq] at hK hK'
  rename_i R Q
  have he := congrArg D.symm.mark (hK.trans hK'.symm)
  simp only [WindowTranslation.mark_symm_mark] at he
  exact hd R rfl (congrArg some he.symm)

def ordinaryLanguage (K : ℕ) (start stop : Option (State M)) : Language α :=
  {w | w.length ≤ K ∧ ∃ f : ℤ → α, Realizes w 0 f ∧
    Ordinary B S T f 0 w.length start stop}

theorem ordinaryLanguage_finite [Finite α] (K : ℕ) (start stop : Option (State M)) :
    (ordinaryLanguage B S T K start stop : Set (List α)).Finite :=
  (List.finite_length_le α K).subset fun _ h => h.1

theorem ordinaryLanguage_iff {K : ℕ} {w : List α} (ha : a ≤ b) (hw : piece f a b = w)
    (start stop : Option (State M)) :
    w ∈ ordinaryLanguage B S T K start stop ↔ w.length ≤ K ∧ Ordinary B S T f a b start stop := by
  have hlen : (w.length : ℤ) = b - a := by rw [← hw]; exact length_piece ha
  constructor
  · rintro ⟨hK, g, hg, hOrd⟩
    have hpiece : piece g 0 w.length = w := by simpa only [Int.zero_add] using realizes_piece hg
    obtain ⟨E⟩ := WindowTranslation.of_piece_eq
      (show (0 : ℤ) ≤ w.length by omega) ha (hpiece.trans hw.symm)
    exact ⟨hK, Ordinary.translate B S T E hOrd⟩
  · rintro ⟨hK, hOrd⟩
    let g (i : ℤ) := f (i + a)
    let E : WindowTranslation f g a b 0 w.length := {
      shift := -a
      left_eq := by omega
      right_eq := by omega
      agrees := fun i _ _ => by dsimp [g]; rw [show i + -a + a = i by omega] }
    have hg : Realizes w 0 g := by
      apply realizes_iff_segment.mpr
      calc
        segment g 0 w.length = piece f a b := by
          change segment (fun i => f (i + a)) 0 w.length = piece f a b
          rw [segment_translate, Int.zero_add, piece, ← hlen, Int.toNat_natCast]
        _ = w := hw
    exact ⟨hK, g, hg, Ordinary.translate B S T E hOrd⟩

def paddingLanguage (C : Set (List α)) (N : ℕ) : Language α :=
  {w | ∃ c ∈ C, w = wordPower c N}

theorem paddingLanguage_finite (hC : C.Finite) (N : ℕ) :
    (paddingLanguage C N : Set (List α)).Finite := by
  have he : (paddingLanguage C N : Set (List α)) = (wordPower · N) '' C := by
    ext w
    exact exists_congr (fun c => and_congr_right (fun _ => eq_comm))
  rw [he]
  exact hC.image _

/-- Formula (13.3), built from the four bounded ordinary-factor tests. -/
def periodicExpression (K N : ℕ) (x y : State M) : Language α :=
  ordinaryLanguage B S T K (some x) (some y) +
    ordinaryLanguage B S T K (some x) none *
      (ordinaryLanguage B S T K none none + paddingLanguage C N)∗ *
      ordinaryLanguage B S T K none (some y)

theorem periodicExpression_height [Finite α] (hC : C.Finite) (K N : ℕ) (x y : State M) :
    AtMost 1 (periodicExpression B S T K N x y) := by
  have hOrd := fun i j => ordinaryLanguage_finite B S T K i j
  exact (AtMost.finite (hOrd _ _)).add
    (((AtMost.finite (hOrd _ _)).mul
      ((AtMost.finite (hOrd _ _)).add (AtMost.finite (paddingLanguage_finite hC N))).kstar).mul
        (AtMost.finite (hOrd _ _)))

end StarHeight.Powers
