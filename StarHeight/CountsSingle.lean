module

public import StarHeight.CountsPrimitive

/-! Counting labels whose complement has a star-free Kleene closure. -/

@[expose] public section

open scoped Computability

namespace StarHeight

variable {α : Type*} {P : Language α}

private def testedCode (P : Language α) (test : Codeword P → Bool) (b : Bool) : Language α :=
  {w | ∃ a : Codeword P, a.val = w ∧ test a = b}

private theorem testedCode_le (test : Codeword P → Bool) (b : Bool) :
    testedCode P test b ≤ P := by
  rintro _ ⟨a, rfl, _⟩
  exact a.property

private theorem testedCode_finite (hfin : Set.Finite (P : Set (List α)))
    (test : Codeword P → Bool) (b : Bool) : Set.Finite (testedCode P test b : Set (List α)) :=
  hfin.subset (testedCode_le test b)

private theorem testedCode_nil (test : Codeword P → Bool) :
    parsedFiber P (List.countP test) 0 = (testedCode P test false)∗ := by
  ext w
  rw [mem_parsedFiber, Language.mem_kstar]
  constructor
  · rintro ⟨v, rfl, h⟩
    refine ⟨v.map Subtype.val, rfl, ?_⟩
    rintro u hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    exact ⟨a, rfl, Bool.eq_false_iff.mpr ((List.countP_eq_zero.mp h) a ha)⟩
  · rintro ⟨v, rfl, hv⟩
    let p := v.pmap (fun w h => (⟨w, h⟩ : Codeword P))
      (fun w h => testedCode_le test false (hv w h))
    have hp : p.map Subtype.val = v := by simp [p, List.map_pmap]
    refine ⟨p, by simp [decode, hp], List.countP_eq_zero.mpr ?_⟩
    intro a ha
    have hmem := List.mem_map_of_mem (f := Subtype.val) ha
    rw [hp] at hmem
    obtain ⟨b, eb, hb⟩ := hv _ hmem
    have e : b = a := Subtype.ext eb
    subst b
    simp [hb]

private theorem exists_first_test {A : Type*} (test : A → Bool)
    (l : List A) {n : ℕ} (h : l.countP test = n + 1) :
    ∃ u a v, l = u ++ a :: v ∧ u.countP test = 0 ∧ test a = true ∧ v.countP test = n := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.countP_cons] at h
    by_cases ha : test a = true
    · exact ⟨[], a, l, rfl, rfl, ha, by simp only [ha, ↓reduceIte] at h; omega⟩
    · rw [ite_eq_right ha, add_zero] at h
      obtain ⟨u, b, v, he, hu, hb, hv⟩ := ih h
      exact ⟨a :: u, b, v, congrArg (a :: ·) he, by simp [ha, hu], hb, hv⟩

private theorem parsedFiber_countP_succ (test : Codeword P → Bool) (n : ℕ) :
    parsedFiber P (List.countP test) (n + 1) =
      parsedFiber P (List.countP test) 0 * (testedCode P test true *
        parsedFiber P (List.countP test) n) := by
  ext w
  rw [mem_parsedFiber, Language.mem_mul]
  constructor
  · rintro ⟨l, rfl, h⟩
    obtain ⟨u, a, v, rfl, hu, ha, hv⟩ := exists_first_test test l h
    refine ⟨decode P u, ⟨u, rfl, hu⟩, a.val ++ decode P v, ?_, by simp⟩
    exact Language.append_mem_mul ⟨a, rfl, ha⟩ ⟨v, rfl, hv⟩
  · rintro ⟨_, ⟨u, rfl, hu⟩, y, hy, rfl⟩
    obtain ⟨_, ⟨a, rfl, ha⟩, _, ⟨v, rfl, hv⟩, rfl⟩ := Language.mem_mul.mp hy
    exact ⟨u ++ a :: v, by simp, by simp [hu, ha, hv]⟩

private theorem parsedFiber_countP (test : Codeword P → Bool) (n : ℕ) :
    parsedFiber P (List.countP test) n =
      (testedCode P test false)∗ *
        (testedCode P test true * (testedCode P test false)∗) ^ n := by
  induction n with
  | zero => simp [testedCode_nil]
  | succ n ih =>
    rw [parsedFiber_countP_succ, testedCode_nil, ih, pow_succ']
    simp only [mul_assoc]

private theorem parsedFiber_countP_mod (test : Codeword P → Bool) {m r : ℕ} (hr : r < m) :
    parsedFiber P (fun w => w.countP test % m) r =
      (testedCode P test false)∗ *
        (testedCode P test true * (testedCode P test false)∗) ^ r *
          ((testedCode P test true * (testedCode P test false)∗) ^ m)∗ := by
  let L := (testedCode P test false)∗
  let Q := testedCode P test true * L
  change _ = L * Q ^ r * (Q ^ m)∗
  rw [show (Q ^ m)∗ = ⨆ q, (Q ^ m) ^ q from Language.kstar_eq_iSup_pow _,
    Language.mul_iSup]
  have e (q : ℕ) : L * Q ^ r * (Q ^ m) ^ q =
      parsedFiber P (List.countP test) (r + m * q) := by
    rw [mul_assoc, ← pow_mul, ← pow_add, parsedFiber_countP]
  simp only [e]
  ext w
  rw [mem_parsedFiber, Language.mem_iSup]
  simp only [mem_parsedFiber]
  constructor
  · rintro ⟨v, rfl, hv⟩
    exact ⟨v.countP test / m, v, rfl, by rw [← hv, Nat.mod_add_div]⟩
  · rintro ⟨q, v, rfl, e⟩
    exact ⟨v, rfl, by rw [e, Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩

private theorem atMost_one_countP_mod (hfin : Set.Finite (P : Set (List α)))
    (test : Codeword P → Bool) (h : AtMost 0 (testedCode P test false)∗)
    {m : ℕ} (hm : 0 < m) (r : ℕ) :
    AtMost 1 (parsedFiber P (fun w => w.countP test % m) r) := by
  by_cases hr : r < m
  · rw [parsedFiber_countP_mod test hr]
    have hc := (AtMost.finite (n := 0) (testedCode_finite hfin test true)).mul h
    exact ((h.mul (hc.pow r)).mono (by decide)).mul (hc.pow m).kstar
  · have Hz : parsedFiber P (fun w => w.countP test % m) r = 0 := by
      ext w
      change (∃ v : List (Codeword P), decode P v = w ∧ v.countP test % m = r) ↔ False
      refine ⟨?_, False.elim⟩
      rintro ⟨v, _, h⟩
      exact hr (h ▸ Nat.mod_lt _ hm)
    rw [Hz]
    exact AtMost.zero

private theorem countP_partition {A : Type*} (test : A → Bool) (w : List A) :
    w.countP test + w.countP (fun a => !test a) = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.countP_cons, List.length_cons]
    cases test a <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, add_zero] <;> omega

private theorem subsequenceCount_singleton [DecidableEq α] (a : α) (w : List α) :
    subsequenceCount [a] w = w.countP (fun b => decide (a = b)) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    exact (subsequenceCountBy_cons _ a [] b w).trans (by
      simp only [subsequenceCountBy_nil_pattern, List.countP_cons, ← ih, subsequenceCount])

/-- The occurrence count of a codeword whose own iteration is star-free has height-one
residue fibers. -/
theorem atMost_one_subsequenceCount_fiber_singleton_of_starFree [DecidableEq α]
    (hP : IsPrefixCode P) (hfin : Set.Finite (P : Set (List α))) (a : Codeword P)
    (ha : AtMost 0 (({a.val} : Language α)∗)) {m : ℕ} (hm : 0 < m) (r : ℕ) :
    AtMost 1 (subsequenceCountFiber P [a] m r) := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let test (b : Codeword P) := decide (a = b)
  let test' (b : Codeword P) := ! test b
  have he : testedCode P test' false = ({a.val} : Language α) := by
    ext w
    change (∃ b : Codeword P, b.val = w ∧ (!decide (a = b)) = false) ↔ w = a.val
    simp only [Bool.not_eq_false', decide_eq_true_eq]
    constructor
    · rintro ⟨b, rfl, rfl⟩
      rfl
    · rintro rfl
      exact ⟨a, rfl, rfl⟩
  have hNot : ∀ r : ℕ, AtMost 1 (parsedFiber P (fun w => w.countP test' % m) r) := by
    apply atMost_one_countP_mod hfin test' _ hm
    rwa [he]
  let f : Bool → List (Codeword P) → ZMod m := fun i w =>
    if i then (w.length : ZMod m) else (w.countP test' : ZMod m)
  have hf (i : Bool) (b : ZMod m) : AtMost 1 (parsedFiber P (f i) b) := by
    have eq (u : List (Codeword P) → ℕ) :
        parsedFiber P (fun w => (u w : ZMod m)) b =
          parsedFiber P (fun w => u w % m) b.val := by
      ext w
      simp only [mem_parsedFiber]
      constructor
      · rintro ⟨v, e, h⟩
        exact ⟨v, e, (ZMod.val_natCast _ _).symm.trans (congrArg ZMod.val h)⟩
      · rintro ⟨v, e, h⟩
        exact ⟨v, e, by rw [← ZMod.natCast_mod, h, ZMod.natCast_zmod_val]⟩
    cases i
    · change AtMost 1 (parsedFiber P (fun w => (w.countP test' : ZMod m)) b)
      rw [eq]
      exact hNot _
    · change AtMost 1 (parsedFiber P (fun w => (w.length : ZMod m)) b)
      rw [eq]
      exact atMost_one_parsedFiber_length_mod hfin hm _
  by_cases hr : r < m
  · have hh := AtMost.parsedFiber_finite_map hP (atMost_one_parsingDomain hfin) hf
      (fun v => v true - v false) (r : ZMod m)
    have eq : subsequenceCountFiber P [a] m r =
        parsedFiber P (fun w => f true w - f false w) (r : ZMod m) := by
      ext w
      simp only [subsequenceCountFiber, mem_parsedFiber, subsequenceCount_singleton]
      have hcast (v : List (Codeword P)) :
          (v.countP test : ZMod m) = f true v - f false v := by
        have e := congrArg (fun x : ℕ => (x : ZMod m)) (countP_partition test v)
        change (v.countP test : ZMod m) =
          (v.length : ZMod m) - (v.countP test' : ZMod m)
        push_cast at e
        exact eq_sub_of_add_eq e
      constructor
      · rintro ⟨v, ev, h⟩
        refine ⟨v, ev, ?_⟩
        rw [← hcast, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hr]
        exact h
      · rintro ⟨v, ev, h⟩
        rw [← hcast, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hr] at h
        exact ⟨v, ev, h⟩
    rw [eq]
    exact hh
  · have eq : subsequenceCountFiber P [a] m r = 0 := by
      ext w
      change (∃ v : List (Codeword P), decode P v = w ∧ subsequenceCount [a] v % m = r) ↔ False
      refine ⟨?_, False.elim⟩
      rintro ⟨v, _, e⟩
      exact hr (e ▸ Nat.mod_lt _ hm)
    rw [eq]
    exact AtMost.zero

theorem atMost_one_subsequenceCount_fiber_singleton_of_primitive [DecidableEq α]
    (hP : IsPrefixCode P) (hfin : Set.Finite (P : Set (List α))) (a : Codeword P)
    (ha : IsPrimitiveWord a.val) {m : ℕ} (hm : 0 < m) (r : ℕ) :
    AtMost 1 (subsequenceCountFiber P [a] m r) :=
  atMost_one_subsequenceCount_fiber_singleton_of_starFree hP hfin a
    (atMost_zero_singleton_star_of_primitive _ ha) hm r

end StarHeight
