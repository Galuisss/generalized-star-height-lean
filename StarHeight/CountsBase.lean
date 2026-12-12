module

public import StarHeight.CountsLabels
public import StarHeight.CountsPackets

/-! Single-label count residues, including imprimitive representatives. -/

@[expose] public section

open scoped Computability BigOperators
open List OAI.GeneralizedStarHeight.PeriodicTemplates

namespace StarHeight

universe u
variable {A α : Type u} {B : Type*}

def FibersAtMost (n : ℕ) (L : A → Language α) (f : List A → B) : Prop :=
  ∀ r, AtMost n (labeledFiber L f r)

theorem FibersAtMost.map {n : ℕ} {L : A → Language α} (hL : IsLabelCode L)
    (hD : AtMost n (⨆ a, L a)∗) [Finite B] {f : List A → B}
    (hf : FibersAtMost n L f) {C : Type*} (g : B → C) :
    FibersAtMost n L (g ∘ f) :=
  fun r => AtMost.labeledFiber_finite_map hL (ι := Unit) (f := fun _ => f) hD (fun _ => hf)
    (fun v => g (v ())) r

theorem FibersAtMost.sub {n : ℕ} {L : A → Language α} (hL : IsLabelCode L)
    (hD : AtMost n (⨆ a, L a)∗) [Finite B] [Sub B] {f g : List A → B}
    (hf : FibersAtMost n L f) (hg : FibersAtMost n L g) :
    FibersAtMost n L (fun w => f w - g w) := by
  intro r
  refine AtMost.labeledFiber_finite_map hL (ι := Bool)
    (f := fun i w => if i then f w else g w) hD ?_
    (fun v => v true - v false) r
  intro i
  cases i <;> assumption

theorem FibersAtMost.sum {n : ℕ} {L : A → Language α} (hL : IsLabelCode L)
    (hD : AtMost n (⨆ a, L a)∗) [AddCommMonoid B] [Finite B]
    {ι : Type*} (s : Finset ι) (f : ι → List A → B)
    (hf : ∀ i ∈ s, FibersAtMost n L (f i)) :
    FibersAtMost n L (fun w => ∑ i ∈ s, f i w) := by
  classical
  have e (w : List A) : ∑ i ∈ s, f i w = ∑ i : s, f i.val w := by
    simpa using (Finset.sum_attach s (fun i => f i w)).symm
  intro r
  simp only [e]
  exact AtMost.labeledFiber_finite_map hL (ι := s) (f := fun i => f i.val) hD
    (fun i => hf i.val i.property) (fun v => ∑ i, v i) r

theorem FibersAtMost.mul {n : ℕ} {L : A → Language α} (hL : IsLabelCode L)
    (hD : AtMost n (⨆ a, L a)∗) [Finite B] [Mul B] {f g : List A → B}
    (hf : FibersAtMost n L f) (hg : FibersAtMost n L g) :
    FibersAtMost n L (fun w => f w * g w) := by
  intro r
  refine AtMost.labeledFiber_finite_map hL (ι := Bool)
    (f := fun i w => if i then f w else g w) hD ?_
    (fun v => v true * v false) r
  intro i
  cases i <;> assumption

theorem FibersAtMost.listSum {n : ℕ} {L : A → Language α} (hL : IsLabelCode L)
    (hD : AtMost n (⨆ a, L a)∗) [Finite B] [AddMonoid B]
    {ι : Type*} (l : List ι) (f : ι → List A → B)
    (hf : ∀ i ∈ l, FibersAtMost n L (f i)) :
    FibersAtMost n L (fun w => (l.map fun i => f i w).sum) := by
  induction l with
  | nil => exact atMost_labeledFiber_const hD 0
  | cons x l ih =>
    intro r
    exact AtMost.labeledFiber_finite_map hL (ι := Bool)
      (f := fun i w => if i then f x w else (l.map fun i => f i w).sum) hD
      (fun i => Bool.rec (ih fun a ha => hf a (List.mem_cons_of_mem _ ha)) (hf x (by simp)) i)
      (fun v => v true + v false) r

def labelCount [DecidableEq A] (a : A) (w : List A) : ℕ :=
  w.countP fun b => decide (a = b)

private theorem labelCount_append [DecidableEq A] (a : A) (v w : List A) :
    labelCount a (v ++ w) = labelCount a v + labelCount a w :=
  List.countP_append

private theorem labelCount_replicate [DecidableEq A] (a b : A) (n : ℕ) :
    labelCount a (List.replicate n b) = if a = b then n else 0 := by
  simp only [labelCount, List.countP_replicate, decide_eq_true_eq]

private theorem count_flatMap [DecidableEq A] [DecidableEq B] [Fintype B]
    (a : A) (f : B → List A) (w : List B) :
    labelCount a (w.flatMap f) = ∑ b, labelCount b w * labelCount a (f b) := by
  induction w with
  | nil => simp [labelCount]
  | cons b w ih =>
    rw [List.flatMap_cons, labelCount_append, ih]
    simp only [labelCount, List.countP_cons, decide_eq_true_eq, add_mul, Finset.sum_add_distrib]
    have e (x : B) : (if x = b then 1 else 0) * (List.countP (fun y => decide (a = y)) (f x)) =
        if x = b then List.countP (fun y => decide (a = y)) (f x) else 0 := by
      split <;> simp_all
    simp_rw [e]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), add_comm]

private theorem fibers_relabel {L : A → Language α} (hL : IsLabelCode L)
    {C : Type u} (g : C → List A) (f : List A → B) (b : B) :
    labeledFiber (fun c => wordLanguage L (g c)) (fun w => f (w.flatMap g)) b =
      (⨆ c, wordLanguage L (g c))∗ ⊓ labeledFiber L f b := by
  ext w
  constructor
  · rintro ⟨v, hv, he⟩
    exact ⟨(wordLanguage_mem_iSup_star _ _).mpr ⟨v, hv⟩,
      ⟨v.flatMap g, by rwa [wordLanguage_flatten_map], he⟩⟩
  · rintro ⟨hdom, hf⟩
    obtain ⟨v, hv⟩ := (wordLanguage_mem_iSup_star _ _).mp hdom
    have hm : w ∈ wordLanguage L (v.flatMap g) := by rwa [wordLanguage_flatten_map]
    exact ⟨v, hv, (hL.mem_labeledFiber hm _ _).mp hf⟩

private theorem packetRep_eq (rep : A → List α) (a : A) {m : ℕ}
    (k : Fin m) (b : {b : A // b ≠ a}) :
    ((packetLabels a m (.inr (k, b))).map rep).flatten =
      wordPower (rep a) k.val ++ rep b.val := by
  simp only [packetLabels, List.map_append, List.map_replicate, List.map_cons, List.map_nil,
    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    wordPower_replicate]

private theorem packetLabels_length_le (a : A) {m : ℕ} (p : Packet a m) :
    (packetLabels a m p).length ≤ m := by
  cases p with
  | inl p => simp [packetLabels]
  | inr p => simp only [packetLabels, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]; exact Nat.succ_le_of_lt p.1.isLt

private theorem labelCount_packet_inr [DecidableEq A] (a c : A) {m : ℕ}
    (k : Fin m) (b : {b : A // b ≠ a}) :
    labelCount c (packetLabels a m (.inr (k, b))) =
      (if c = a then k.val else 0) + if c = b.val then 1 else 0 := by
  rw [packetLabels, labelCount_append, labelCount_replicate]
  simp [labelCount]

/-- The single-label step for the counting induction. It only needs star-free
closures of short words with primitive representatives. -/
theorem fibersAtMost_labelCount [Finite A] [DecidableEq A] {L : A → Language α}
    (hL : IsLabelCode L) (h0 : ∀ a, AtMost 0 (L a)) (rep : A → List α)
    (hrep : ∀ a, rep a ∈ L a) {m : ℕ} (hm : 0 < m)
    (hstar : ∀ v : List A, v.length ≤ m → IsPrimitiveWord (v.map rep).flatten →
      AtMost 0 (wordLanguage L v)∗) (a : A) :
    FibersAtMost 1 L (fun w => (labelCount a w : ZMod m)) := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  have base (b : A) (hb : IsPrimitiveWord (rep b)) :
      FibersAtMost 1 L (fun w => (labelCount b w : ZMod m)) := by
    intro r
    rw [labeledFiber_zmod_val]
    have h : AtMost 0 (wordLanguage L [b])∗ := hstar [b] (by simpa using Nat.succ_le_of_lt hm) (by simpa using hb)
    simp only [wordLanguage_cons, wordLanguage_nil, mul_one] at h
    exact atMost_labeledFiber_singleton_countP_mod hL h0 b h hm _
  by_cases hprim : IsPrimitiveWord (rep a)
  · exact base a hprim
  let P := Packet a m
  let g := packetLabels a m
  let LP (p : P) := wordLanguage L (g p)
  have : Fintype P := Fintype.ofFinite P
  have hLP : IsLabelCode LP := by
    refine ⟨?_, ?_⟩
    · intro p hp
      exact packetLabels_nonempty a hm p (hL.wordLanguage_empty hp)
    · intro p q x y hx hy h
      obtain ⟨hpq, e⟩ := hL.wordLanguage_prefix hx hy h
      have he : p = q := packetLabels_prefix_eq a m hpq
      exact ⟨he, e (congrArg g he)⟩
  have hLP0 (p : P) : AtMost 0 (LP p) := atMost_wordLanguage h0 (g p)
  have hD : AtMost 1 (⨆ p, LP p)∗ := atMost_labeledDomain hLP0
  let N (b : A) (s : List P) : ZMod m := labelCount b (s.flatMap g)
  let n (p : P) (s : List P) : ZMod m := labelCount p s
  let good (p : P) := IsPrimitiveWord ((g p).map rep).flatten
  have hgood (p : P) (hp : good p) : FibersAtMost 1 LP (n p) := by
    intro r
    change AtMost 1 (labeledFiber LP (fun s => (labelCount p s : ZMod m)) r)
    rw [labeledFiber_zmod_val]
    exact atMost_labeledFiber_singleton_countP_mod hLP hLP0 p
      (hstar (g p) (packetLabels_length_le a p) hp) hm _
  have hbadUnique (b : {b : A // b ≠ a}) (i j : Fin m)
      (hi : ¬ good (.inr (i, b))) (hj : ¬ good (.inr (j, b))) : i = j := by
    change ¬ IsPrimitiveWord ((packetLabels a m (.inr (i, b))).map rep).flatten at hi
    change ¬ IsPrimitiveWord ((packetLabels a m (.inr (j, b))).map rep).flatten at hj
    rw [packetRep_eq] at hi hj
    apply Fin.ext
    refine bad_extend_pow_unique (rep a) (rep b.val) ?_ ?_ hprim ?_ hi hj
    · exact fun h => hL.1 a (h ▸ hrep a)
    · exact fun h => hL.1 b.val (h ▸ hrep b.val)
    · intro e
      have hp : rep a <+: rep a ++ rep b.val := List.prefix_append _ _
      have hq : rep b.val <+: rep a ++ rep b.val := ⟨rep a, e.symm⟩
      exact (List.prefix_or_prefix_of_prefix hp hq).elim
        (fun h => b.property (hL.2 a b.val _ _ (hrep _) (hrep _) h).1.symm)
        (fun h => b.property (hL.2 b.val a _ _ (hrep _) (hrep _) h).1)
  have hweight (b : {b : A // b ≠ a}) (k : Fin m) (hk : 0 < k.val) :
      FibersAtMost 1 LP (n (.inr (k, b))) := by
    by_cases hgood' : good (.inr (k, b))
    · exact hgood _ hgood'
    let z : Fin m := ⟨0, hm⟩
    have hb : IsPrimitiveWord (rep b.val) := by
      by_contra hbad
      have hzero : ¬ good (.inr (z, b)) := by
        change ¬ IsPrimitiveWord ((packetLabels a m (.inr (z, b))).map rep).flatten
        simpa [packetRep_eq, z] using hbad
      exact hk.ne' (congrArg Fin.val (hbadUnique b k z hgood' hzero))
    have hN : FibersAtMost 1 LP (N b.val) := by
      intro r
      change AtMost 1 (labeledFiber (fun p => wordLanguage L (g p))
        (fun s => (labelCount b.val (s.flatMap g) : ZMod m)) r)
      rw [fibers_relabel hL g (fun s => (labelCount b.val s : ZMod m)) r]
      exact hD.inf (base _ hb _)
    let p : P := .inr (k, b)
    let h (q : P) (s : List P) : ZMod m :=
      n q s * (labelCount b.val (g q) : ZMod m)
    let S : Finset P := Finset.univ.erase p
    have hrest : FibersAtMost 1 LP (fun s => ∑ q ∈ S, h q s) := by
      apply FibersAtMost.sum hLP hD
      intro q hq
      have hqp : q ≠ p := Finset.ne_of_mem_erase hq
      cases q with
      | inl q =>
        have hz : labelCount b.val (g (.inl q)) = 0 := by
          simp [g, packetLabels, labelCount_replicate, b.property]
        simp only [h, hz, Nat.cast_zero, mul_zero]
        exact atMost_labeledFiber_const hD 0
      | inr q =>
        obtain ⟨j, c⟩ := q
        by_cases he : c = b
        · subst c
          have hp' : good (.inr (j, b)) := by
            by_contra hj
            exact hqp (congrArg (fun i : Fin m => Sum.inr (i, b))
              (hbadUnique b j k hj hgood'))
          exact (hgood _ hp').map hLP hD (fun x => x * (labelCount b.val (g (.inr (j, b))) : ZMod m))
        · have hneq : b.val ≠ c.val := fun e => he (Subtype.ext e.symm)
          have hz : labelCount b.val (g (.inr (j, c))) = 0 := by
            change labelCount _ (packetLabels _ _ (.inr _)) = 0
            rw [labelCount_packet_inr]
            simp [b.property, hneq]
          simp only [h, hz, Nat.cast_zero, mul_zero]
          exact atMost_labeledFiber_const hD 0
    have hf := hN.sub hLP hD hrest
    have e (s : List P) : N b.val s - (∑ q ∈ S, h q s) = n p s := by
      have eq : N b.val s = ∑ q : P, h q s := by
        change (labelCount b.val (s.flatMap g) : ZMod m) = _
        rw [count_flatMap]
        push_cast
        rfl
      rw [eq, ← Finset.sum_erase_add _ _ (Finset.mem_univ p)]
      have hpval : labelCount b.val (g p) = 1 := by
        change labelCount _ (packetLabels _ _ (.inr _)) = 1
        rw [labelCount_packet_inr]
        simp [b.property]
      simp [h, hpval, S]
    simpa only [e] using hf
  have htotal : FibersAtMost 1 LP (N a) := by
    have e (s : List P) :
        N a s = ∑ p : P, n p s * (labelCount a (g p) : ZMod m) := by
      change (labelCount a (s.flatMap g) : ZMod m) = _
      rw [count_flatMap]
      push_cast
      rfl
    rw [show N a = _ from funext e]
    apply FibersAtMost.sum hLP hD Finset.univ (fun p s =>
      n p s * (labelCount a (g p) : ZMod m))
    intro p _
    cases p with
    | inl p =>
      have hpval : (labelCount a (g (.inl p)) : ZMod m) = 0 := by
        simp [g, packetLabels, labelCount_replicate]
      simp only [hpval, mul_zero]
      exact atMost_labeledFiber_const hD 0
    | inr p =>
      obtain ⟨i, b⟩ := p
      by_cases hi : 0 < i.val
      · exact (hweight b i hi).map hLP hD (fun x => x * (labelCount a (g (.inr (i, b))) : ZMod m))
      · have hb : a ≠ b.val := b.property.symm
        have hz : labelCount a (g (.inr (i, b))) = 0 := by
          change labelCount _ (packetLabels _ _ (.inr _)) = 0
          rw [labelCount_packet_inr]
          simp [hb, Nat.eq_zero_of_not_pos hi]
        simp only [hz, Nat.cast_zero, mul_zero]
        exact atMost_labeledFiber_const hD 0
  intro r
  have he : labeledFiber L (fun w => (labelCount a w : ZMod m)) r =
      ⨆ i : Fin m, labeledFiber LP (N a) (r - i.val) * wordLanguage L (List.replicate i.val a) := by
    ext w
    rw [mem_labeledFiber, Language.mem_iSup]
    constructor
    · rintro ⟨v, hv, he⟩
      obtain ⟨s, i, e⟩ := exists_packetization a hm v
      change v = s.flatMap g ++ List.replicate i.val a at e
      rw [e, wordLanguage_append, wordLanguage_flatten_map] at hv
      rw [e, labelCount_append, labelCount_replicate, ite_eq_left rfl, Nat.cast_add] at he
      obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hv
      exact ⟨i, x, ⟨s, hx, eq_sub_of_add_eq he⟩, y, hy, rfl⟩
    · rintro ⟨i, x, ⟨s, hx, hs⟩, y, hy, rfl⟩
      refine ⟨s.flatMap g ++ List.replicate i.val a, ?_, ?_⟩
      · rw [wordLanguage_append, wordLanguage_flatten_map]
        exact Language.append_mem_mul hx hy
      · rw [labelCount_append, labelCount_replicate, ite_eq_left rfl, Nat.cast_add]
        exact sub_eq_iff_eq_add.mp hs.symm |>.symm
  rw [he]
  exact AtMost.iSup fun i => (htotal _).mul ((atMost_wordLanguage h0 _).mono (by decide))

end StarHeight
