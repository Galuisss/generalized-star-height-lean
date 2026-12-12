module

public import StarHeight.CountsWords

/-! Repeated grouping with a common cutoff for the length of a skipped run. -/

@[expose] public section

open List
open scoped Computability

namespace StarHeight

universe u
variable {α A : Type u}

/-- The language obtained by expanding each label in a list independently. -/
def wordLanguage (L : A → Language α) : List A → Language α
  | [] => 1
  | a :: w => L a * wordLanguage L w

@[simp] theorem wordLanguage_nil (L : A → Language α) : wordLanguage L [] = 1 :=
  rfl

@[simp] theorem wordLanguage_cons (L : A → Language α) (a : A) (w : List A) :
    wordLanguage L (a :: w) = L a * wordLanguage L w :=
  rfl

theorem wordLanguage_append (L : A → Language α) (v w : List A) :
    wordLanguage L (v ++ w) = wordLanguage L v * wordLanguage L w := by
  induction v with
  | nil => simp
  | cons a v ih => simp [ih, mul_assoc]

theorem wordLanguage_replicate (L : A → Language α) (a : A) (n : ℕ) :
    wordLanguage L (List.replicate n a) = (L a) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, wordLanguage_cons, ih, pow_succ']

theorem wordLanguage_map (L : A → Language α) {B : Type u} (f : B → A) (w : List B) :
    wordLanguage L (w.map f) = wordLanguage (L ∘ f) w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [ih]

theorem wordLanguage_flatten_map (L : A → Language α) {B : Type u} (f : B → List A)
    (w : List B) :
    wordLanguage L (w.flatMap f) = wordLanguage (fun b => wordLanguage L (f b)) w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [wordLanguage_append, ih]

/-- The underlying physical words are prefix-free and determine their label. -/
def IsLabelCode (L : A → Language α) : Prop :=
  (∀ a, [] ∉ L a) ∧
    ∀ a b x y, x ∈ L a → y ∈ L b → x <+: y → a = b ∧ x = y

theorem IsLabelCode.wordLanguage_prefix {L : A → Language α} (hL : IsLabelCode L)
    {v w : List A} {x y : List α}
    (hx : x ∈ wordLanguage L v) (hy : y ∈ wordLanguage L w) (hxy : x <+: y) :
    v <+: w ∧ (v = w → x = y) := by
  induction v generalizing w x y with
  | nil =>
    refine ⟨List.nil_prefix, ?_⟩
    rintro rfl
    exact (show x = [] from hx).trans (show y = [] from hy).symm
  | cons a v ih =>
    obtain ⟨p, hp, q, hq, rfl⟩ := Language.mem_mul.mp hx
    cases w with
    | nil =>
      obtain ⟨r, hr⟩ := hxy
      have eq : p = [] :=
        (List.append_eq_nil_iff.mp (show p ++ (q ++ r) = [] from
          (List.append_assoc _ _ _).symm.trans (hr.trans (show y = [] from hy)))).1
      exact (hL.1 a (eq ▸ hp)).elim
    | cons b w =>
      obtain ⟨r, hr, s, hs, rfl⟩ := Language.mem_mul.mp hy
      have hp' : p <+: r ++ s := (List.prefix_append _ _).trans hxy
      have hr' : r <+: r ++ s := List.prefix_append _ _
      have eq : a = b ∧ p = r := (List.prefix_or_prefix_of_prefix hp' hr').elim
        (hL.2 a b p r hp hr) (fun e =>
          let h := hL.2 b a r p hr hp e
          ⟨h.1.symm, h.2.symm⟩)
      obtain ⟨rfl, rfl⟩ := eq
      have hqs : q <+: s := (List.prefix_append_right_inj p).mp hxy
      obtain ⟨hvw, e⟩ := ih hq hs hqs
      exact ⟨List.cons_prefix_cons.mpr ⟨rfl, hvw⟩,
        fun h => congrArg (p ++ ·) (e (List.cons.inj h).2)⟩

theorem IsLabelCode.wordLanguage_empty {L : A → Language α} (hL : IsLabelCode L)
    {v : List A} (hv : [] ∈ wordLanguage L v) : v = [] := by
  exact ((hL.wordLanguage_prefix hv (show [] ∈ wordLanguage L [] from rfl)
    List.prefix_rfl).1).eq_of_length_le (Nat.zero_le _)

theorem IsLabelCode.relabel {L : A → Language α} (hL : IsLabelCode L)
    {B : Language A} (hB : IsPrefixCode B) :
    IsLabelCode (fun b : Codeword B => wordLanguage L b.val) := by
  refine ⟨fun a h => hB.nonempty (hL.wordLanguage_empty h ▸ a.property), ?_⟩
  intro a b x y hx hy hxy
  obtain ⟨hpre, heq⟩ := hL.wordLanguage_prefix hx hy hxy
  have h := hB.prefix_free a.property b.property hpre
  exact ⟨Subtype.ext h, heq h⟩

/-- A tower is indexed by its current label alphabet. -/
inductive CountTower (α : Type u) (R : ℕ) : Type u → Type (u + 1)
  | letters : CountTower α R α
  | step {A : Type u} (T : CountTower α R A) (B : Language A) (hB : IsPrefixCode B)
      (z : Codeword B) : CountTower α R (Fin (R + 1) × {b : Codeword B // b ≠ z})

namespace CountTower

variable {R : ℕ}

/-- A representative expands each overflow at its least possible length. -/
def labelRep : {A : Type u} → CountTower α R A → A → List α
  | _, .letters, a => [a]
  | _, .step T _ _ z, (r, b) =>
      ((List.replicate r.val z.val ++ [b.val.val]).flatten.map (labelRep T)).flatten

/-- An overflow expands to every run of length at least the cutoff. -/
def labelLanguage : {A : Type u} → CountTower α R A → A → Language α
  | _, .letters, a => {[a]}
  | _, .step T _ _ z, (r, b) =>
      let Z := wordLanguage (labelLanguage T) z.val
      let U := wordLanguage (labelLanguage T) b.val.val
      if r.val < R then Z ^ r.val * U else Z ^ R * Z∗ * U

def wordRep (T : CountTower α R A) (w : List A) : List α :=
  (w.map T.labelRep).flatten

def expands (T : CountTower α R A) (w : List A) : Language α :=
  wordLanguage T.labelLanguage w

def depth : {A : Type u} → CountTower α R A → ℕ
  | _, .letters => 0
  | _, .step T _ _ _ => T.depth + 1

def skippedReps : {A : Type u} → CountTower α R A → List (List α)
  | _, .letters => []
  | _, .step T _ _ z => T.wordRep z.val :: T.skippedReps

/-- A common bound on the intermediate codeword lengths and the condition separating
the skipped words from the earlier rotation classes. -/
def Valid (bmax : ℕ) : {A : Type u} → CountTower α R A → Prop
  | _, .letters => True
  | _, .step T B _ z =>
      T.Valid bmax ∧ Set.Finite (B : Set (List _)) ∧
        (∀ w ∈ B, w.length ≤ bmax) ∧ IsPrimitiveWord (T.wordRep z.val) ∧
          (∀ w ∈ T.skippedReps, ¬ List.IsRotated (T.wordRep z.val) w)

/-- A uniform overlap bound with the same codeword length bound at each step. -/
def overlapBound (bmax : ℕ) : {A : Type u} → CountTower α R A → ℕ
  | _, .letters => 1
  | _, .step T _ _ _ => 1 + 4 * bmax * T.overlapBound bmax

/-- The sync conclusion used at each stage of the counting induction. -/
def StarsAtMost (T : CountTower α R A) (lengthBound : ℕ) : Prop :=
  (∀ a, AtMost 0 (T.labelLanguage a)) ∧
  ∀ w : List A, w.length ≤ lengthBound → IsPrimitiveWord (T.wordRep w) →
    AtMost 0 (T.expands w)∗

theorem wordRep_append (T : CountTower α R A) (v w : List A) :
    T.wordRep (v ++ w) = T.wordRep v ++ T.wordRep w := by
  simp [wordRep]

private theorem runs_prefix_eq {B : Type u} (z b c : B) (hb : b ≠ z)
    (i j : ℕ) (h : List.replicate i z ++ [b] <+: List.replicate j z ++ [c]) :
    i = j ∧ b = c := by
  have hle : i ≤ j := by simpa using h.length_le
  have he := List.prefix_iff_getElem?.mp h i (by simp)
  by_cases hlt : i < j
  · rw [List.getElem?_append_left (by simpa using hlt),
      List.getElem?_eq_getElem (by simpa using hlt), List.getElem_replicate,
      List.getElem_concat_length (by simp)] at he
    exact (hb (Option.some.inj he).symm).elim
  · obtain rfl : i = j := by omega
    simp only [show (List.replicate i z ++ [c])[i]? = some c by
      simpa only [List.length_replicate] using
        (List.getElem?_concat_length (l := List.replicate i z) (a := c)),
      Option.some_inj] at he
    rw [List.getElem_concat_length (by simp) _] at he
    exact ⟨rfl, he.symm⟩

theorem labelLanguage_step_iff {T : CountTower α R A} {B : Language A}
    (hB : IsPrefixCode B) (z : Codeword B) (p : Fin (R + 1) × {b : Codeword B // b ≠ z})
    (w : List α) :
    w ∈ (T.step B hB z).labelLanguage p ↔ ∃ k, min k R = p.1.val ∧
      w ∈ wordLanguage (fun b : Codeword B => T.expands b.val) (List.replicate k z ++ [p.2.val]) := by
  obtain ⟨r, b⟩ := p
  let Z := T.expands z.val
  let U := T.expands b.val.val
  change (w ∈ (if r.val < R then Z ^ r.val * U else Z ^ R * Z∗ * U)) ↔ _
  simp only [wordLanguage_append, wordLanguage_replicate, wordLanguage_cons, wordLanguage_nil,
    mul_one]
  by_cases hr : r.val < R
  · rw [ite_eq_left hr]
    constructor
    · exact fun h => ⟨r.val, min_eq_left hr.le, h⟩
    · rintro ⟨k, hk, h⟩
      have hkr : k < R := by omega
      rw [min_eq_left hkr.le] at hk
      exact hk ▸ h
  · have he : r.val = R := by have := r.isLt; omega
    rw [ite_eq_right hr, he,
      show Z∗ = ⨆ q, Z ^ q from Language.kstar_eq_iSup_pow Z,
      Language.mul_iSup, Language.iSup_mul, Language.mem_iSup]
    simp only [← pow_add]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨R + q, min_eq_right (by omega), hq⟩
    · rintro ⟨k, hkr, hk⟩
      have : R ≤ k := by omega
      exact ⟨k - R, by rwa [show R + (k - R) = k by omega]⟩

theorem labelLanguage_isLabelCode (T : CountTower α R A) : IsLabelCode T.labelLanguage := by
  induction T with
  | letters =>
    refine ⟨fun a e => ?_, ?_⟩
    · change ([] : List α) = [a] at e
      cases e
    · rintro a b x y (rfl : x = [a]) (rfl : y = [b]) h
      have eq := h.eq_of_length (by simp)
      exact ⟨List.singleton_injective eq, eq⟩
  | @step A T B hB z hT =>
    let L (b : Codeword B) := T.expands b.val
    have hL : IsLabelCode L := hT.relabel hB
    constructor
    · intro p hp
      obtain ⟨k, _, h⟩ := (labelLanguage_step_iff hB z p []).mp hp
      have e := hL.wordLanguage_empty h
      have el := congrArg List.length e
      simp at el
    · intro p q x y hx hy hpre
      obtain ⟨i, hi, hxi⟩ := (labelLanguage_step_iff hB z p x).mp hx
      obtain ⟨j, hj, hyj⟩ := (labelLanguage_step_iff hB z q y).mp hy
      obtain ⟨hpq, e⟩ := hL.wordLanguage_prefix hxi hyj hpre
      obtain ⟨rfl, he⟩ := runs_prefix_eq z p.2.val q.2.val p.2.property i j hpq
      have hq : p.2 = q.2 := Subtype.ext he
      exact ⟨Prod.ext (Fin.ext (hi.symm.trans hj)) hq, e (by rw [he])⟩

private theorem wordRep_mem_of_labelRep (T : CountTower α R A)
    (hT : ∀ a, T.labelRep a ∈ T.labelLanguage a) (w : List A) :
    T.wordRep w ∈ T.expands w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact Language.append_mem_mul (hT a) ih

theorem labelRep_mem (T : CountTower α R A) (a : A) : T.labelRep a ∈ T.labelLanguage a := by
  induction T with
  | letters => rfl
  | @step A T B hB z ih =>
    obtain ⟨r, b⟩ := a
    rw [labelLanguage_step_iff hB z]
    refine ⟨r.val, min_eq_left (show r.val ≤ R from Nat.le_of_lt_succ r.isLt), ?_⟩
    change ((List.replicate r.val z.val ++ [b.val.val]).flatten.map T.labelRep).flatten ∈
      wordLanguage (fun x : Codeword B => wordLanguage T.labelLanguage x.val)
        (List.replicate r.val z ++ [b.val])
    rw [← wordLanguage_flatten_map T.labelLanguage Subtype.val]
    have eq : (List.replicate r.val z ++ [b.val]).flatMap Subtype.val =
        (List.replicate r.val z.val ++ [b.val.val]).flatten := by
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.flatten_append, List.flatten_cons, List.flatten_nil, List.flatMap_replicate]
    rw [eq]
    exact wordRep_mem_of_labelRep T ih _

theorem wordRep_mem (T : CountTower α R A) (w : List A) :
    T.wordRep w ∈ T.expands w :=
  wordRep_mem_of_labelRep T T.labelRep_mem w

theorem labelLanguage_step_height {T : CountTower α R A} {B : Language A}
    (hB : IsPrefixCode B) (z : Codeword B) {n : ℕ} (hT : T.StarsAtMost n)
    (hz : z.val.length ≤ n) (hprim : IsPrimitiveWord (T.wordRep z.val))
    (a : Fin (R + 1) × {b : Codeword B // b ≠ z}) :
    AtMost 0 ((T.step B hB z).labelLanguage a) := by
  obtain ⟨r, b⟩ := a
  change AtMost 0
    (if r.val < R then T.expands z.val ^ r.val * T.expands b.val.val
      else T.expands z.val ^ R * (T.expands z.val)∗ * T.expands b.val.val)
  have hu (w : List A) : AtMost 0 (T.expands w) := by
    induction w with
    | nil => exact AtMost.one
    | cons a w ih => exact (hT.1 a).mul ih
  split
  · exact ((hu z.val).pow r.val).mul (hu _)
  · exact (((hu z.val).pow R).mul (hT.2 _ hz hprim)).mul (hu _)

theorem letter_wordLanguage (w : List α) :
    wordLanguage (fun a : α => ({[a]} : Language α)) w = {w} := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih, singleton_mul]

theorem letters_starsAtMost (lengthBound : ℕ) :
    (CountTower.letters : CountTower α R α).StarsAtMost lengthBound := by
  constructor
  · exact AtMost.letter
  · intro w _ hw
    change AtMost 0 (wordLanguage (fun a : α => ({[a]} : Language α)) w)∗
    rw [letter_wordLanguage]
    have e (v : List α) : (v.map (fun a : α => [a])).flatten = v := by
      induction v with
      | nil => rfl
      | cons a v ih => simp [ih]
    exact atMost_zero_singleton_star_of_primitive w (by
      change IsPrimitiveWord (w.map (fun a : α => [a])).flatten at hw
      rwa [e] at hw)

end CountTower

end StarHeight
