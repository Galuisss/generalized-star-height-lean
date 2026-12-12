module

public import StarHeight.CountsTower
public import StarHeight.CountsSingle

/-! Modular fibers for prefix codes partitioned into labeled languages. -/

@[expose] public section

open scoped Computability
open List

namespace StarHeight

universe u
variable {A α : Type u} {B : Type*}

theorem wordLanguage_mem_iSup_star (L : A → Language α) (w : List α) :
    w ∈ (⨆ a, L a)∗ ↔ ∃ v, w ∈ wordLanguage L v := by
  constructor
  · rw [Language.mem_kstar]
    rintro ⟨words, rfl, hall⟩
    induction words with
    | nil => exact ⟨[], rfl⟩
    | cons x words ih =>
      have hx := hall x (by simp)
      obtain ⟨a, ha⟩ := Language.mem_iSup.mp hx
      obtain ⟨v, hv⟩ := ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))
      exact ⟨a :: v, Language.append_mem_mul ha hv⟩
  · rintro ⟨v, hv⟩
    induction v generalizing w with
    | nil =>
      obtain rfl : w = [] := hv
      exact Language.nil_mem_kstar _
    | cons a v ih =>
      obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hv
      have h : (⨆ a, L a) * (⨆ a, L a)∗ ≤ (⨆ a, L a)∗ := mul_kstar_le_kstar
      exact h (Language.append_mem_mul (Language.mem_iSup.mpr ⟨a, hx⟩) (ih y hy))

/-- The words that parse into labels for which a given function takes a specified value. -/
def labeledFiber (L : A → Language α) (f : List A → B) (b : B) : Language α :=
  {w | ∃ v, w ∈ wordLanguage L v ∧ f v = b}

@[simp] theorem mem_labeledFiber (L : A → Language α) (f : List A → B) (b : B) (w : List α) :
    w ∈ labeledFiber L f b ↔ ∃ v, w ∈ wordLanguage L v ∧ f v = b := Iff.rfl

theorem IsLabelCode.mem_labeledFiber {L : A → Language α} (hL : IsLabelCode L)
    {v : List A} {w : List α} (hw : w ∈ wordLanguage L v) (f : List A → B) (b : B) :
    w ∈ labeledFiber L f b ↔ f v = b := by
  constructor
  · rintro ⟨u, hu, e⟩
    have hp := (hL.wordLanguage_prefix hw hu List.prefix_rfl).1
    have hq := (hL.wordLanguage_prefix hu hw List.prefix_rfl).1
    exact (hp.eq_of_length_le hq.length_le).symm ▸ e
  · intro h
    exact ⟨v, hw, h⟩

theorem atMost_wordLanguage {L : A → Language α} {n : ℕ} (hL : ∀ a, AtMost n (L a))
    (w : List A) : AtMost n (wordLanguage L w) := by
  induction w with
  | nil => exact AtMost.one
  | cons a w ih => exact (hL a).mul ih

theorem atMost_labeledDomain [Finite A] {L : A → Language α}
    (hL : ∀ a, AtMost 0 (L a)) : AtMost 1 (⨆ a, L a)∗ :=
  (AtMost.iSup hL).kstar

theorem atMost_labeledFiber_const {L : A → Language α} {n : ℕ}
    (hD : AtMost n (⨆ a, L a)∗) (b r : B) : AtMost n (labeledFiber L (fun _ => b) r) := by
  by_cases he : b = r
  · have e : labeledFiber L (fun _ => b) r = (⨆ a, L a)∗ := by
      ext w
      simp [mem_labeledFiber, he, wordLanguage_mem_iSup_star]
    rwa [e]
  · have e : labeledFiber L (fun _ => b) r = 0 := by
      ext w
      change (∃ v, w ∈ wordLanguage L v ∧ b = r) ↔ False
      simp [he]
    rw [e]
    exact AtMost.zero

theorem AtMost.labeledFiber_finite_map {L : A → Language α} (hL : IsLabelCode L)
    {ι : Type*} [Finite ι] {C : ι → Type*} [∀ i, Finite (C i)]
    {n : ℕ} {f : (i : ι) → List A → C i} (hD : AtMost n (⨆ a, L a)∗)
    (hf : ∀ i c, AtMost n (labeledFiber L (f i) c))
    (g : ((i : ι) → C i) → B) (b : B) :
    AtMost n (labeledFiber L (fun w => g (fun i => f i w)) b) := by
  let fibers (v : (i : ι) → C i) := (⨆ a, L a)∗ ⊓ (⨅ i, labeledFiber L (f i) (v i))
  have hFib (v : (i : ι) → C i) : AtMost n (fibers v) := by
    apply hD.inf
    simpa only [compl_iSup, compl_compl] using
      (AtMost.iSup fun i => (hf i (v i)).compl).compl
  let vals := {v : ((i : ι) → C i) // g v = b}
  have eq : labeledFiber L (fun w => g (fun i => f i w)) b = ⨆ v : vals, fibers v.val := by
    ext w
    rw [mem_labeledFiber, Language.mem_iSup]
    constructor
    · rintro ⟨u, hu, e⟩
      exact ⟨⟨fun i => f i u, e⟩, (wordLanguage_mem_iSup_star _ _).mpr ⟨u, hu⟩,
        Set.mem_iInter.mpr (fun i => (hL.mem_labeledFiber hu _ _).mpr rfl)⟩
    · rintro ⟨v, hdom, hv⟩
      obtain ⟨u, hu⟩ := (wordLanguage_mem_iSup_star _ _).mp hdom
      have e : (fun i => f i u) = v.val :=
        funext fun i => (hL.mem_labeledFiber hu _ _).mp (Set.mem_iInter.mp hv i)
      exact ⟨u, hu, e ▸ v.property⟩
  rw [eq]
  exact AtMost.iSup (fun v : vals => hFib v.val)

private theorem labeledFiber_length (L : A → Language α) (k : ℕ) :
    labeledFiber L List.length k = (⨆ a, L a) ^ k := by
  ext w
  induction k generalizing w with
  | zero =>
    rw [pow_zero, mem_labeledFiber]
    constructor
    · rintro ⟨v, hv, he⟩
      obtain rfl : v = [] := List.length_eq_zero_iff.mp he
      exact hv
    · intro hw
      exact ⟨[], hw, rfl⟩
  | succ k ih =>
    rw [pow_succ', Language.mem_mul, mem_labeledFiber]
    constructor
    · rintro ⟨_ | ⟨a, v⟩, hv, he⟩
      · cases he
      · obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hv
        exact ⟨x, Language.mem_iSup.mpr ⟨a, hx⟩, y,
          (ih y).mp ⟨v, hy, Nat.succ.inj he⟩, rfl⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨a, ha⟩ := Language.mem_iSup.mp hx
      obtain ⟨v, hv, he⟩ := (ih y).mpr hy
      exact ⟨a :: v, Language.append_mem_mul ha hv, congrArg Nat.succ he⟩

private theorem labeledFiber_length_mod (L : A → Language α) {m r : ℕ} (hr : r < m) :
    labeledFiber L (fun w => w.length % m) r = (((⨆ a, L a) ^ m)∗ * (⨆ a, L a) ^ r) := by
  let Q := (⨆ a, L a)
  change _ = (Q ^ m)∗ * Q ^ r
  rw [show (Q ^ m)∗ = ⨆ q, (Q ^ m) ^ q from Language.kstar_eq_iSup_pow _,
    Language.iSup_mul]
  have e (q : ℕ) : (Q ^ m) ^ q * Q ^ r =
      labeledFiber L List.length (m * q + r) := by
    rw [← pow_mul, ← pow_add, labeledFiber_length]
  simp only [e]
  ext w
  rw [mem_labeledFiber, Language.mem_iSup]
  simp only [mem_labeledFiber]
  constructor
  · rintro ⟨v, hv, he⟩
    exact ⟨v.length / m, v, hv, by rw [← he, Nat.add_comm, Nat.mod_add_div]⟩
  · rintro ⟨q, v, hv, he⟩
    exact ⟨v, hv, by rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩

theorem atMost_labeledFiber_nat_mod_of_lt {L : A → Language α} (f : List A → ℕ) {m : ℕ}
    (hm : 0 < m) (h : ∀ r < m, AtMost 1 (labeledFiber L (fun w => f w % m) r))
    (r : ℕ) : AtMost 1 (labeledFiber L (fun w => f w % m) r) := by
  by_cases hr : r < m
  · exact h r hr
  · have hz : labeledFiber L (fun w => f w % m) r = 0 := by
      ext w
      change (∃ v, w ∈ wordLanguage L v ∧ f v % m = r) ↔ False
      refine ⟨?_, False.elim⟩
      rintro ⟨v, _, h⟩
      exact hr (h ▸ Nat.mod_lt _ hm)
    rw [hz]
    exact AtMost.zero

theorem atMost_labeledFiber_length_mod [Finite A] {L : A → Language α}
    (hL : ∀ a, AtMost 0 (L a)) {m : ℕ} (hm : 0 < m) (r : ℕ) :
    AtMost 1 (labeledFiber L (fun w => w.length % m) r) := by
  apply atMost_labeledFiber_nat_mod_of_lt List.length hm _ r
  intro r hr
  rw [labeledFiber_length_mod L hr]
  have h := AtMost.iSup hL
  exact (h.pow m).kstar.mul ((h.pow r).mono (by decide))

def testedLanguage (L : A → Language α) (test : A → Bool) (b : Bool) : Language α :=
  ⨆ a : {a // test a = b}, L a.val

private theorem labeledFiber_countP_zero (L : A → Language α) (test : A → Bool) :
    labeledFiber L (List.countP test) 0 = (testedLanguage L test false)∗ := by
  ext w
  rw [mem_labeledFiber, testedLanguage, wordLanguage_mem_iSup_star]
  constructor
  · rintro ⟨v, hv, hc⟩
    have hfalse : ∀ a ∈ v, test a = false :=
      fun a ha => Bool.eq_false_iff.mpr ((List.countP_eq_zero.mp hc) a ha)
    let u := v.pmap (fun a h => (⟨a, h⟩ : {a // test a = false})) hfalse
    have he : u.map Subtype.val = v := by simp [u, List.map_pmap]
    refine ⟨u, ?_⟩
    change w ∈ wordLanguage (L ∘ Subtype.val) u
    rwa [← wordLanguage_map, he]
  · rintro ⟨v, hv⟩
    refine ⟨v.map Subtype.val, ?_, List.countP_eq_zero.mpr ?_⟩
    · rw [wordLanguage_map]
      exact hv
    · rintro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      simp [b.property]

private theorem first_test {test : A → Bool} (l : List A) {n : ℕ} (h : l.countP test = n + 1) :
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

private theorem labeledFiber_countP_succ (L : A → Language α) (test : A → Bool) (n : ℕ) :
    labeledFiber L (List.countP test) (n + 1) = labeledFiber L (List.countP test) 0 *
      (testedLanguage L test true * labeledFiber L (List.countP test) n) := by
  ext w
  rw [mem_labeledFiber, Language.mem_mul]
  constructor
  · rintro ⟨l, hl, h⟩
    obtain ⟨u, a, v, rfl, hu, ha, hv⟩ := first_test l h
    rw [wordLanguage_append, wordLanguage_cons] at hl
    obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hl
    obtain ⟨z, hz, w, hw, rfl⟩ := Language.mem_mul.mp hy
    exact ⟨x, ⟨u, hx, hu⟩, z ++ w, Language.append_mem_mul
      (Language.mem_iSup.mpr ⟨⟨a, ha⟩, hz⟩) ⟨v, hw, hv⟩, rfl⟩
  · rintro ⟨x, ⟨u, hu, h0⟩, y, hy, rfl⟩
    obtain ⟨z, hz, w, ⟨v, hv, hc⟩, rfl⟩ := Language.mem_mul.mp hy
    obtain ⟨⟨a, ha⟩, hza⟩ := Language.mem_iSup.mp hz
    refine ⟨u ++ a :: v, ?_, by simp [h0, ha, hc]⟩
    rw [wordLanguage_append, wordLanguage_cons]
    exact Language.append_mem_mul hu (Language.append_mem_mul hza hv)

private theorem labeledFiber_countP (L : A → Language α) (test : A → Bool) (n : ℕ) :
    labeledFiber L (List.countP test) n =
      (testedLanguage L test false)∗ * (testedLanguage L test true * (testedLanguage L test false)∗) ^ n := by
  induction n with
  | zero => simp [labeledFiber_countP_zero]
  | succ n ih =>
    rw [labeledFiber_countP_succ, labeledFiber_countP_zero, ih, pow_succ']
    simp only [mul_assoc]

private theorem labeledFiber_countP_mod (L : A → Language α) (test : A → Bool)
    {m r : ℕ} (hr : r < m) :
    labeledFiber L (fun w => w.countP test % m) r =
      (testedLanguage L test false)∗ *
        (testedLanguage L test true * (testedLanguage L test false)∗) ^ r *
          ((testedLanguage L test true * (testedLanguage L test false)∗) ^ m)∗ := by
  let D := (testedLanguage L test false)∗
  let Q := testedLanguage L test true * D
  change _ = D * Q ^ r * (Q ^ m)∗
  rw [show (Q ^ m)∗ = ⨆ q, (Q ^ m) ^ q from Language.kstar_eq_iSup_pow _,
    Language.mul_iSup]
  have e (q : ℕ) : D * Q ^ r * (Q ^ m) ^ q =
      labeledFiber L (List.countP test) (r + m * q) := by
    rw [mul_assoc, ← pow_mul, ← pow_add, labeledFiber_countP]
  simp only [e]
  ext w
  rw [mem_labeledFiber, Language.mem_iSup]
  simp only [mem_labeledFiber]
  constructor
  · rintro ⟨v, hv, he⟩
    exact ⟨v.countP test / m, v, hv, by rw [← he, Nat.mod_add_div]⟩
  · rintro ⟨q, v, hv, e⟩
    exact ⟨v, hv, by rw [e, Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩

theorem atMost_labeledFiber_countP_mod [Finite A] {L : A → Language α}
    (h0 : ∀ a, AtMost 0 (L a)) (test : A → Bool)
    (h : AtMost 0 (testedLanguage L test false)∗) {m : ℕ} (hm : 0 < m) (r : ℕ) :
    AtMost 1 (labeledFiber L (fun w => w.countP test % m) r) := by
  apply atMost_labeledFiber_nat_mod_of_lt (List.countP test) hm _ r
  intro r hr
  rw [labeledFiber_countP_mod L test hr]
  have hc := (AtMost.iSup (fun a : {a // test a = true} => h0 a.val)).mul h
  exact ((h.mul (hc.pow r)).mono (by decide)).mul (hc.pow m).kstar

theorem labeledFiber_zmod_val {L : A → Language α} {m : ℕ} [NeZero m]
    (f : List A → ℕ) (r : ZMod m) :
    labeledFiber L (fun w => (f w : ZMod m)) r = labeledFiber L (fun w => f w % m) r.val := by
  ext w
  simp only [mem_labeledFiber, ← ZMod.val_natCast, (ZMod.val_injective m).eq_iff]

theorem atMost_labeledFiber_singleton_countP_mod [Finite A] [DecidableEq A] {L : A → Language α}
    (hL : IsLabelCode L) (h0 : ∀ a, AtMost 0 (L a)) (a : A) (ha : AtMost 0 (L a)∗)
    {m : ℕ} (hm : 0 < m) (r : ℕ) :
    AtMost 1 (labeledFiber L (fun w => w.countP (fun b => decide (a = b)) % m) r) := by
  have : NeZero m := ⟨hm.ne'⟩
  let test (b : A) := decide (a = b)
  let test' (b : A) := !test b
  have he : testedLanguage L test' false = L a := by
    ext w
    simp only [testedLanguage, Language.mem_iSup, Subtype.exists, exists_prop, test', test,
      Bool.not_eq_false', decide_eq_true_eq]
    exact ⟨fun ⟨_, rfl, h⟩ => h, fun h => ⟨a, rfl, h⟩⟩
  let f : Bool → List A → ZMod m := fun i w =>
    if i then (w.length : ZMod m) else (w.countP test' : ZMod m)
  have hf (i : Bool) (b : ZMod m) : AtMost 1 (labeledFiber L (f i) b) := by
    cases i
    · change AtMost 1 (labeledFiber L (fun w => (w.countP test' : ZMod m)) b)
      rw [labeledFiber_zmod_val]
      exact atMost_labeledFiber_countP_mod h0 test' (he.symm ▸ ha) hm _
    · change AtMost 1 (labeledFiber L (fun w => (w.length : ZMod m)) b)
      rw [labeledFiber_zmod_val]
      exact atMost_labeledFiber_length_mod h0 hm _
  apply atMost_labeledFiber_nat_mod_of_lt (List.countP test) hm _ r
  intro r hr
  have hh := AtMost.labeledFiber_finite_map hL (atMost_labeledDomain h0) hf
    (fun v => v true - v false) (r : ZMod m)
  have hcast (v : List A) : (v.countP test : ZMod m) = f true v - f false v := by
    have e : (v.countP test + v.countP test' : ℕ) = v.length := by
      induction v with
      | nil => rfl
      | cons a v ih =>
        simp only [List.countP_cons, List.length_cons]
        change v.countP test + (if test a then 1 else 0) +
          (v.countP test' + (if !test a then 1 else 0)) = v.length + 1
        cases test a <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
          ↓reduceIte, add_zero] <;> omega
    have hcast := congrArg (fun n : ℕ => (n : ZMod m)) e
    push_cast at hcast
    exact eq_sub_of_add_eq hcast
  have eq : labeledFiber L (fun v => f true v - f false v) (r : ZMod m) =
      labeledFiber L (fun v => v.countP test % m) r := by
    simp_rw [← hcast, labeledFiber_zmod_val, ZMod.val_natCast, Nat.mod_eq_of_lt hr]
  rwa [eq] at hh

end StarHeight
