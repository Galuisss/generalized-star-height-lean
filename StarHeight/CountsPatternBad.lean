module

public import StarHeight.CountsInduction
public import StarHeight.CountsGrouping

/-! Packet counts when every label in the target pattern is imprimitive. -/

@[expose] public section

open scoped Computability BigOperators
open List OAI.GeneralizedStarHeight.PeriodicTemplates

namespace StarHeight

universe u
variable {A α : Type u}

private def packetEnd {a : A} {m : ℕ} : Packet a m → Option A
  | .inl _ => none
  | .inr (_, b) => some b.val

private theorem mem_packetEnd_ne {a : A} {m : ℕ} (p : Packet a m) (b : A)
    (h : packetEnd p = some b) : b ≠ a := by
  cases p with
  | inl p => cases h
  | inr p =>
    obtain rfl : p.2.val = b := Option.some.inj h
    exact p.2.property

private theorem count_skip_packet_run [DecidableEq A] (a b : A) (h : b ≠ a)
    (i : ℕ) (v w : List A) :
    subsequenceCount (b :: v) (List.replicate i a ++ w) = subsequenceCount (b :: v) w := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ, List.cons_append, subsequenceCount_cons, ite_eq_right h, add_zero, ih]

private theorem count_packet_ends [DecidableEq A] {a : A} {m : ℕ} (v : List A)
    (hv : ∀ b ∈ v, b ≠ a) (w : List (Packet a m)) :
    subsequenceCount v (w.flatMap (packetLabels a m)) =
      subsequenceCountBy (fun b p => decide (packetEnd p = some b)) v w := by
  induction w generalizing v with
  | nil => cases v <;> rfl
  | cons p w ih =>
    cases v with
    | nil => simp [subsequenceCount]
    | cons b v =>
      have hb := hv b (by simp)
      have ht : ∀ c ∈ v, c ≠ a := fun c hc => hv c (List.mem_cons_of_mem _ hc)
      cases p with
      | inl p =>
        simp only [List.flatMap_cons, packetLabels, count_skip_packet_run a b hb,
          subsequenceCountBy_cons, packetEnd, reduceCtorEq, decide_false, Bool.false_eq_true,
          ↓reduceIte, add_zero, ih _ hv]
      | inr p =>
        obtain ⟨i, c⟩ := p
        simp only [List.flatMap_cons, packetLabels, List.append_assoc, List.singleton_append,
          count_skip_packet_run a b hb, subsequenceCount_cons, subsequenceCountBy_cons,
          packetEnd, Option.some_inj, decide_eq_true_eq, ih _ hv, ih _ ht]
        simp only [eq_comm (a := b) (b := c.val)]


private theorem countBy_natCast {X Y R : Type*} [Semiring R] (test : X → Y → Bool)
    (v : List X) (w : List Y) :
    (subsequenceCountBy test v w : R) =
      subsequenceWeight (fun b a => if test b a then 1 else 0) v w := by
  induction w generalizing v with
  | nil => cases v <;> simp
  | cons a w ih =>
    cases v with
    | nil => simp
    | cons b v =>
      rw [subsequenceCountBy_cons, subsequenceWeight_cons, Nat.cast_add, ih (b :: v)]
      cases test b a <;> simp [ih v]

private theorem coefficient_packet_ends [DecidableEq A] {a : A} {m : ℕ}
    (v : List A) (s : List (Packet a m)) (hlen : v.length = s.length) :
    (List.zipWith (fun b p => if decide (packetEnd p = some b) then (1 : ZMod m) else 0) v s).prod =
      if s.map packetEnd = v.map some then 1 else 0 := by
  induction v generalizing s with
  | nil =>
    obtain rfl : s = [] := List.length_eq_zero_iff.mp hlen.symm
    simp
  | cons a v ih =>
    cases s with
    | nil => simp at hlen
    | cons p s =>
      rw [List.zipWith_cons_cons, List.prod_cons, ih s (Nat.succ.inj hlen)]
      simp only [List.map_cons, decide_eq_true_eq, List.cons.injEq]
      by_cases h₀ : packetEnd p = some a <;>
        by_cases h₁ : s.map packetEnd = v.map some <;> simp [h₀, h₁]

private theorem packetRep_bad_unique [DecidableEq A] {L : A → Language α} (hL : IsLabelCode L)
    (rep : A → List α) (hrep : ∀ a, rep a ∈ L a)
    {a : A} (ha : ¬ IsPrimitiveWord (rep a)) {m : ℕ}
    (b : {b : A // b ≠ a}) (i j : Fin m)
    (hi : ¬ IsPrimitiveWord ((packetLabels a m (.inr (i, b))).map rep).flatten)
    (hj : ¬ IsPrimitiveWord ((packetLabels a m (.inr (j, b))).map rep).flatten) :
    i = j := by
  simp only [packetLabels, List.map_append, List.map_replicate, List.map_cons, List.map_nil,
    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, ← wordPower_replicate]
    at hi hj
  apply Fin.ext
  refine bad_extend_pow_unique (rep a) (rep b.val) ?_ ?_ ha ?_ hi hj
  · exact fun h => hL.1 a (h ▸ hrep a)
  · exact fun h => hL.1 b.val (h ▸ hrep b.val)
  · intro e
    have hp : rep a <+: rep a ++ rep b.val := List.prefix_append _ _
    have hq : rep b.val <+: rep a ++ rep b.val := ⟨rep a, e.symm⟩
    exact (List.prefix_or_prefix_of_prefix hp hq).elim
      (fun h => b.property (hL.2 a b.val _ _ (hrep _) (hrep _) h).1.symm)
      (fun h => b.property (hL.2 b.val a _ _ (hrep _) (hrep _) h).1)

private theorem unique_bad_packet_pattern [DecidableEq A] {L : A → Language α}
    (hL : IsLabelCode L) (rep : A → List α) (hrep : ∀ a, rep a ∈ L a)
    {a : A} (ha : ¬ IsPrimitiveWord (rep a)) {m : ℕ} (p q : List (Packet a m))
    (hp : ∀ c ∈ p, ¬ IsPrimitiveWord ((packetLabels a m c).map rep).flatten)
    (hq : ∀ c ∈ q, ¬ IsPrimitiveWord ((packetLabels a m c).map rep).flatten)
    (hn : ∀ c ∈ p, packetEnd c ≠ none)
    (he : p.map packetEnd = q.map packetEnd) : p = q := by
  induction p generalizing q with
  | nil => simpa using he
  | cons c p ih =>
    cases q with
    | nil => simp at he
    | cons d q =>
      obtain ⟨hcd, htail⟩ := List.cons.inj he
      have h₁ := hp c (by simp)
      have h₂ := hq d (by simp)
      have hc := hn c (by simp)
      have eq : c = d := by
        cases c with
        | inl c => exact (hc rfl).elim
        | inr c =>
          cases d with
          | inl d => cases hcd
          | inr d =>
            obtain ⟨i, b⟩ := c
            obtain ⟨j, c⟩ := d
            have eb : b = c := Subtype.ext (Option.some.inj hcd)
            subst c
            exact congrArg (fun i => Sum.inr (i, b))
              (packetRep_bad_unique hL rep hrep ha b i j h₁ h₂)
      exact congrArg₂ List.cons eq (ih q
        (fun c hc => hp c (List.mem_cons_of_mem _ hc))
        (fun c hc => hq c (List.mem_cons_of_mem _ hc))
        (fun c hc => hn c (List.mem_cons_of_mem _ hc)) htail)

private theorem fibersAtMost_relabel {B : Type u} {C : Type*} {n : ℕ} {L : A → Language α}
    (hL : IsLabelCode L) (g : B → List A)
    (hD : AtMost n (⨆ b, wordLanguage L (g b))∗) {f : List A → C}
    (hf : FibersAtMost n L f) :
    FibersAtMost n (fun b => wordLanguage L (g b)) (fun w => f (w.flatMap g)) := by
  intro r
  have eq : labeledFiber (fun b => wordLanguage L (g b)) (fun w => f (w.flatMap g)) r =
      (⨆ b, wordLanguage L (g b))∗ ⊓ labeledFiber L f r := by
    ext w
    constructor
    · rintro ⟨v, hv, he⟩
      exact ⟨(wordLanguage_mem_iSup_star _ _).mpr ⟨v, hv⟩,
        ⟨v.flatMap g, by rwa [wordLanguage_flatten_map], he⟩⟩
    · rintro ⟨hdom, hf⟩
      obtain ⟨v, hv⟩ := (wordLanguage_mem_iSup_star _ _).mp hdom
      have hm : w ∈ wordLanguage L (v.flatMap g) := by rwa [wordLanguage_flatten_map]
      exact ⟨v, hv, (hL.mem_labeledFiber hm _ _).mp hf⟩
  rw [eq]
  exact hD.inf (hf r)

/-- A bad packet pattern can be recovered from the corresponding terminal-label
pattern by subtracting every other packet pattern with the same terminals. -/
private theorem fibersAtMost_recover_bad_packet [Finite A] [DecidableEq A]
    {L : A → Language α} (hL : IsLabelCode L) (h0 : ∀ a, AtMost 0 (L a))
    (rep : A → List α) (hrep : ∀ a, rep a ∈ L a)
    {m : ℕ} (hm : 0 < m) {a : A} (ha : ¬ IsPrimitiveWord (rep a))
    (p : List (Packet a m)) (v : List A) (hv : p.map packetEnd = v.map some)
    (hb : ∀ c ∈ p, ¬ IsPrimitiveWord ((packetLabels a m c).map rep).flatten)
    (hMain : FibersAtMost 1 L (fun w => (subsequenceCount v w : ZMod m)))
    (hGood : ∀ q : List (Packet a m), q.length = v.length →
      (∃ c ∈ q, IsPrimitiveWord ((packetLabels a m c).map rep).flatten) →
      FibersAtMost 1 (packetLanguage L a m) (fun w => (subsequenceCount q w : ZMod m))) :
    FibersAtMost 1 (packetLanguage L a m) (fun w => (subsequenceCount p w : ZMod m)) := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  let P := Packet a m
  let _ : Fintype P := Fintype.ofFinite P
  let g := packetLabels a m
  let LP := packetLanguage L a m
  have hLP : IsLabelCode LP := packetLanguage_isLabelCode hL a hm
  have hD : AtMost 1 (⨆ b, LP b)∗ := atMost_labeledDomain (fun b => atMost_wordLanguage h0 (g b))
  have hE : p.length = v.length := by simpa using congrArg List.length hv
  have hvNe : ∀ b ∈ v, b ≠ a := by
    intro b hb
    have hmem : some b ∈ p.map packetEnd := by rw [hv]; exact List.mem_map_of_mem hb
    obtain ⟨c, hc, he⟩ := List.mem_map.mp hmem
    exact mem_packetEnd_ne c b he
  have hPN : ∀ c ∈ p, packetEnd c ≠ none := by
    intro c hc he
    have hm : none ∈ p.map packetEnd := he ▸ List.mem_map_of_mem hc
    rw [hv, List.mem_map] at hm
    obtain ⟨a, _, hf⟩ := hm
    cases hf
  have hOriginal : FibersAtMost 1 LP (fun w => (subsequenceCount v (w.flatMap g) : ZMod m)) :=
    fibersAtMost_relabel hL g hD hMain
  let p₀ (i : Fin v.length) : P := p[i.val]'(hE.symm ▸ i.isLt)
  have hep₀ : List.ofFn p₀ = p := by
    apply List.ext_getElem
    · simp [hE]
    · intro n h₁ h₂
      simp [p₀]
  let F (q : Fin v.length → P) (w : List P) : ZMod m :=
    if (List.ofFn q).map packetEnd = v.map some then subsequenceCount (List.ofFn q) w else 0
  have e (w : List P) : (subsequenceCount v (w.flatMap g) : ZMod m) =
      ∑ q : Fin v.length → P, F q w := by
    rw [count_packet_ends v hvNe, countBy_natCast, subsequenceWeight_eq_sum_counts]
    apply Finset.sum_congr rfl
    intro q _
    rw [coefficient_packet_ends _ _ (by simp)]
    by_cases he : (List.ofFn q).map packetEnd = v.map some <;>
      simp only [F, he, ↓reduceIte, one_mul, zero_mul]
  let S := (Finset.univ : Finset (Fin v.length → P)).erase p₀
  have hRest : FibersAtMost 1 LP (fun w => ∑ q ∈ S, F q w) := by
    apply FibersAtMost.sum hLP hD
    intro q hq
    by_cases he : (List.ofFn q).map packetEnd = v.map some
    · have hgood : ∃ c ∈ List.ofFn q, IsPrimitiveWord ((g c).map rep).flatten := by
        by_contra hh
        push Not at hh
        have heq := unique_bad_packet_pattern hL rep hrep ha p (List.ofFn q) hb hh hPN
          (hv.trans he.symm)
        have eq : p₀ = q := by
          apply List.ofFn_injective
          exact hep₀.trans heq
        exact (Finset.ne_of_mem_erase hq) eq.symm
      have h := hGood (List.ofFn q) (by simp) hgood
      simpa only [F, he, ↓reduceIte] using h
    · simp only [F, he, ↓reduceIte]
      exact atMost_labeledFiber_const hD (0 : ZMod m)
  have eq (w : List P) : (subsequenceCount v (w.flatMap g) : ZMod m) -
      (∑ q ∈ S, F q w) = (subsequenceCount p w : ZMod m) := by
    rw [e, ← Finset.sum_erase_add _ _ (Finset.mem_univ p₀), add_sub_cancel_left]
    change (if (List.ofFn p₀).map packetEnd = v.map some then
      (subsequenceCount (List.ofFn p₀) w : ZMod m) else 0) = _
    rw [hep₀, hv, ite_eq_left rfl]
  exact (congrArg (FibersAtMost 1 LP) (funext eq)).mp (hOriginal.sub hLP hD hRest)


theorem labelCount_as_count [DecidableEq A] (a : A) (w : List A) :
    labelCount a w = subsequenceCount [a] w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [subsequenceCount_cons]
    simp only [labelCount, List.countP_cons, decide_eq_true_eq] at ih ⊢
    rw [ih]
    simp [subsequenceCount]

private theorem packet_weight_nonzero {a : A} [DecidableEq A] {m : ℕ} (b : A)
    (p : Packet a m) (h : (subsequenceCount [b] (packetLabels a m p) : ZMod m) ≠ 0) :
    packetEnd p ≠ none := by
  cases p with
  | inr p => simp [packetEnd]
  | inl p =>
    rw [← labelCount_as_count] at h
    simp only [labelCount, packetLabels, List.countP_replicate, decide_eq_true_eq] at h
    by_cases he : b = a <;> simp [he] at h

private theorem nonzero_packet_weights {a : A} [DecidableEq A] {m : ℕ} (v : List A)
    (p : List (Packet a m)) (he : v.length = p.length)
    (h : (List.zipWith (fun b r => (subsequenceCount [b] (packetLabels a m r) : ZMod m)) v p).prod ≠ 0) :
    ∀ r ∈ p, packetEnd r ≠ none := by
  induction v generalizing p with
  | nil =>
    obtain rfl : p = [] := List.length_eq_zero_iff.mp he.symm
    simp
  | cons b v ih =>
    cases p with
    | nil => simp
    | cons q p =>
      rw [List.zipWith_cons_cons, List.prod_cons] at h
      have hq : (subsequenceCount [b] (packetLabels a m q) : ZMod m) ≠ 0 :=
        fun he => h (by simp [he])
      have hp : (List.zipWith (fun b r =>
            (subsequenceCount [b] (packetLabels a m r) : ZMod m)) v p).prod ≠ 0 :=
        fun he => h (by simp [he])
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact packet_weight_nonzero _ _ hq
      · exact ih p (Nat.succ.inj he) hp r hr

private theorem map_end_eq_some_filterMap {a : A} {m : ℕ} (p : List (Packet a m))
    (h : ∀ r ∈ p, packetEnd r ≠ none) :
    p.map packetEnd = (p.filterMap packetEnd).map some := by
  induction p with
  | nil => rfl
  | cons r p ih =>
    have hr := h r (by simp)
    have hp := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    cases he : packetEnd r with
    | none => exact (hr he).elim
    | some b => simp [he, hp]

private theorem first_bad_packet_positive_end [DecidableEq A]
    {L : A → Language α} (hL : IsLabelCode L)
    (rep : A → List α) (hrep : ∀ a, rep a ∈ L a)
    {m : ℕ} (hm : 0 < m) (a : A) (ha : ¬ IsPrimitiveWord (rep a))
    (p : Packet a m)
    (hp : ¬ IsPrimitiveWord ((packetLabels a m p).map rep).flatten)
    (hnz : (subsequenceCount [a] (packetLabels a m p) : ZMod m) ≠ 0) :
    ∃ b, packetEnd p = some b ∧ IsPrimitiveWord (rep b) := by
  cases p with
  | inl p => exact (packet_weight_nonzero a (.inl p) hnz rfl).elim
  | inr p =>
    obtain ⟨i, b⟩ := p
    refine ⟨b.val, rfl, ?_⟩
    by_contra hbad
    let zero : Fin m := ⟨0, hm⟩
    have hz : ¬ IsPrimitiveWord ((packetLabels a m (.inr (zero, b))).map rep).flatten := by
      simpa [packetLabels, zero] using hbad
    have h := packetRep_bad_unique hL rep hrep ha b i zero hp hz
    subst i
    rw [← labelCount_as_count] at hnz
    simp [labelCount, packetLabels, zero, b.property.symm] at hnz

private theorem map_singleton_of_length (p : List (List A)) (he : p.length = p.flatten.length)
    (hReal : ∀ l ∈ p, l ≠ []) : p = p.flatten.map (fun a => [a]) := by
  have hLE (l : List (List A)) (h₀ : ∀ l' ∈ l, l' ≠ []) : l.length ≤ l.flatten.length := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      have hx := List.length_pos_of_ne_nil (h₀ x (by simp))
      have h := ih (fun l' h' => h₀ l' (List.mem_cons_of_mem _ h'))
      simp only [List.length_cons, List.flatten_cons, List.length_append]
      omega
  induction p with
  | nil => rfl
  | cons x p ih =>
    have hTail : ∀ l ∈ p, l ≠ [] := fun l hl => hReal l (List.mem_cons_of_mem _ hl)
    have hx := List.length_pos_of_ne_nil (hReal x (by simp))
    have hle := hLE p hTail
    simp only [List.length_cons, List.flatten_cons, List.length_append] at he
    have hx1 : x.length = 1 := by omega
    have e : p.length = p.flatten.length := by omega
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hx1
    simp only [List.flatten_cons, List.singleton_append, List.map_cons]
    exact congrArg ([a] :: ·) (ih e hTail)

private theorem singletons_partition {v : List A} {p : List (List A)}
    (hp : p ∈ patternPartitions v) (he : p.length = v.length) :
    p = v.map (fun a => [a]) := by
  have h := patternPartitions_flatten v hp
  rw [← h]
  exact map_singleton_of_length p (he.trans (congrArg List.length h.symm)) (patternPartitions_nonempty_pieces v hp)

private theorem fibersAtMost_complete_packets [Finite A] [DecidableEq A]
    {L : A → Language α} (hL : IsLabelCode L) (h0 : ∀ a, AtMost 0 (L a))
    (rep : A → List α) (hrep : ∀ a, rep a ∈ L a) {n m : ℕ} (hm : 0 < m)
    (a : A) (ha : ¬ IsPrimitiveWord (rep a))
    (hGood : ∀ v : List A, v.length = n → (∃ b ∈ v, IsPrimitiveWord (rep b)) →
      FibersAtMost 1 L (fun w => (subsequenceCount v w : ZMod m)))
    (hPOrd : OrdinaryCountsBelow n m (packetLanguage L a m))
    (hPGood : ∀ p : List (Packet a m), p.length = n →
      (∃ c ∈ p, IsPrimitiveWord ((packetLabels a m c).map rep).flatten) →
      FibersAtMost 1 (packetLanguage L a m) (fun w => (subsequenceCount p w : ZMod m)))
    (v : List A) (hv : (a :: v).length = n) :
    FibersAtMost 1 (packetLanguage L a m)
      (fun w => (subsequenceCount (a :: v) (w.flatMap (packetLabels a m)) : ZMod m)) := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  let P := Packet a m
  let _ : Fintype P := Fintype.ofFinite P
  let g := packetLabels a m
  let LP := packetLanguage L a m
  have hLP : IsLabelCode LP := packetLanguage_isLabelCode hL a hm
  have hD : AtMost 1 (⨆ b, LP b)∗ := atMost_labeledDomain (fun b => atMost_wordLanguage h0 (g b))
  let weight (b c : A) : ZMod m := if decide (b = c) then 1 else 0
  let f (p : List (List A)) (w : List P) :=
    subsequenceWeight (fun s b => subsequenceWeight weight s (g b)) p w
  have hF (p : List (List A)) (hp : p ∈ patternPartitions (a :: v)) : FibersAtMost 1 LP (f p) := by
    by_cases hlt : p.length < n
    · exact fibersAtMost_subsequenceWeight hLP hD
        (n := p.length) (fun u hu => hPOrd u (hu.trans_lt hlt)) _ _ le_rfl
    · have he : p.length = (a :: v).length := by
        have := patternPartitions_length_le _ hp
        omega
      obtain rfl : p = (a :: v).map (fun a => [a]) := singletons_partition hp he
      have e (w : List P) : f ((a :: v).map (fun a => [a])) w =
          ∑ p : Fin (a :: v).length → P,
            (List.zipWith (fun c r => (subsequenceCount [c] (g r) : ZMod m))
              (a :: v) (List.ofFn p)).prod * (subsequenceCount (List.ofFn p) w : ZMod m) := by
        dsimp [f]
        rw [subsequenceWeight_map_pattern, subsequenceWeight_eq_sum_counts]
        congr 1
        funext p
        congr 3
        funext c r
        exact (countBy_natCast (fun x y => decide (x = y)) [c] (g r)).symm
      refine (congrArg (FibersAtMost 1 LP) (funext e)).mpr (FibersAtMost.sum hLP hD Finset.univ _ ?_)
      intro p _
      let q := List.ofFn p
      let coeff := (List.zipWith (fun c r => (subsequenceCount [c] (g r) : ZMod m)) (a :: v) q).prod
      change FibersAtMost 1 LP (fun w => coeff * (subsequenceCount q w : ZMod m))
      by_cases hc : coeff = 0
      · simp only [hc, zero_mul]
        exact atMost_labeledFiber_const hD 0
      · apply FibersAtMost.map hLP hD (g := fun x => coeff * x)
        have hql : q.length = n := by simpa [q] using hv
        by_cases hGoodQ : ∃ b ∈ q, IsPrimitiveWord ((g b).map rep).flatten
        · exact hPGood q hql hGoodQ
        · push Not at hGoodQ
          have heP : q.map packetEnd = (q.filterMap packetEnd).map some :=
            map_end_eq_some_filterMap q (nonzero_packet_weights (a :: v) q (hv.trans hql.symm) hc)
          have hVlen : (q.filterMap packetEnd).length = n := by
            have h := congrArg List.length heP
            simp only [List.length_map] at h
            omega
          have hGoodEnd : ∃ b ∈ q.filterMap packetEnd, IsPrimitiveWord (rep b) := by
            cases hq : q with
            | nil => simp [hq] at hql; simp only [List.length_cons] at hv; omega
            | cons p ps =>
              have heCoeff : (subsequenceCount [a] (g p) : ZMod m) ≠ 0 := by
                intro e
                apply hc
                simp only [coeff, hq, List.zipWith_cons_cons, List.prod_cons, e, zero_mul]
              obtain ⟨b, heb, hb⟩ := first_bad_packet_positive_end hL rep hrep hm a ha p
                (hGoodQ p (by simp [hq])) heCoeff
              exact ⟨b, by simp [heb], hb⟩
          exact fibersAtMost_recover_bad_packet hL h0 rep hrep hm ha q _ heP hGoodQ
            (hGood _ hVlen hGoodEnd) (fun q hq hg => hPGood q (hq.trans hVlen) hg)
  let parts := (patternPartitions (a :: v)).attach
  have e (w : List P) : (subsequenceCount (a :: v) (w.flatMap g) : ZMod m) =
      (parts.map fun p => f p.val w).sum := by
    change (subsequenceCountBy (fun b c => decide (b = c)) (a :: v) (w.flatMap g) : ZMod m) = _
    rw [countBy_natCast, subsequenceWeight_flatMap]
    exact congrArg List.sum (List.attach_map_val (l := patternPartitions (a :: v))
      (f := fun p => f p w)).symm
  exact (congrArg (FibersAtMost 1 LP) (funext e)).mpr
    (FibersAtMost.listSum hLP hD parts (fun p => f p.val) (fun p _ => hF p.val p.property))


/-- Packet regrouping accounts for every pattern of length `n` once all shorter packet
counts and the same-length patterns with a primitive representative are available. -/
theorem fibersAtMost_pattern_of_packets [Finite A] [DecidableEq A]
    {L : A → Language α} (hL : IsLabelCode L) (h0 : ∀ a, AtMost 0 (L a))
    (rep : A → List α) (hrep : ∀ a, rep a ∈ L a) {n m : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hGood : ∀ v : List A, v.length = n → (∃ b ∈ v, IsPrimitiveWord (rep b)) →
      FibersAtMost 1 L (fun w => (subsequenceCount v w : ZMod m)))
    (hPOrd : ∀ a, OrdinaryCountsBelow n m (packetLanguage L a m))
    (hPGood : ∀ (a : A) (p : List (Packet a m)), p.length = n →
      (∃ c ∈ p, IsPrimitiveWord ((packetLabels a m c).map rep).flatten) →
      FibersAtMost 1 (packetLanguage L a m) (fun w => (subsequenceCount p w : ZMod m)))
    (v : List A) (hv : v.length = n) :
    FibersAtMost 1 L (fun w => (subsequenceCount v w : ZMod m)) := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  by_cases hgood : ∃ b ∈ v, IsPrimitiveWord (rep b)
  · exact hGood v hv hgood
  · push Not at hgood
    cases v with
    | nil => simp at hv; omega
    | cons a v =>
      have ha := hgood a (by simp)
      let P := Packet a m
      let g := packetLabels a m
      let LP := packetLanguage L a m
      have hLP : IsLabelCode LP := packetLanguage_isLabelCode hL a hm
      have hD : AtMost 1 (⨆ b, LP b)∗ :=
        atMost_labeledDomain (fun b => atMost_wordLanguage h0 (g b))
      have hComplete := fibersAtMost_complete_packets hL h0 rep hrep hm a ha hGood
        (hPOrd a) (hPGood a) v hv
      let F (r : Fin m) (w : List P) : ZMod m :=
        subsequenceCount (a :: v) (w.flatMap g ++ List.replicate r.val a)
      have hRem (r : Fin m) : FibersAtMost 1 LP (F r) := by
        let weight (b c : A) : ZMod m := if decide (b = c) then 1 else 0
        let f (p : List A × List A) (w : List P) :=
          (subsequenceCount p.1 (w.flatMap g) : ZMod m) *
            (subsequenceCount p.2 (List.replicate r.val a) : ZMod m)
        have hF (p : List A × List A) (hp : p ∈ prefixSuffixCuts (a :: v)) :
            FibersAtMost 1 LP (f p) := by
          have hape := (mem_prefixSuffixCuts p (a :: v)).mp hp
          have hlen := congrArg List.length hape
          simp only [List.length_append, hv] at hlen
          by_cases hlt : p.1.length < n
          · have hshort := fibersAtMost_subsequenceWeight_flatMap hLP hD (n := p.1.length)
              (fun u hu => hPOrd a u (hu.trans_lt hlt)) weight g p.1 le_rfl
            have e (w : List P) : subsequenceWeight weight p.1 (w.flatMap g) =
                (subsequenceCount p.1 (w.flatMap g) : ZMod m) :=
              (countBy_natCast (fun b c => decide (b = c)) p.1 (w.flatMap g)).symm
            have hshort' : FibersAtMost 1 LP (fun w => (subsequenceCount p.1 (w.flatMap g) : ZMod m)) :=
              (congrArg (FibersAtMost 1 LP) (funext e)).mp hshort
            exact hshort'.map hLP hD (fun x => x * (subsequenceCount p.2 (List.replicate r.val a) : ZMod m))
          · have hnil : p.2 = [] := List.length_eq_zero_iff.mp (by omega)
            have hsame : p.1 = a :: v := by simpa [hnil] using hape
            simpa only [f, hsame, hnil, subsequenceCount, subsequenceCountBy_nil_pattern,
              Nat.cast_one, mul_one] using hComplete
        let cuts := (prefixSuffixCuts (a :: v)).attach
        have e (w : List P) : F r w = (cuts.map fun p => f p.val w).sum := by
          change (subsequenceCountBy (fun b c => decide (b = c))
            (a :: v) (w.flatMap g ++ List.replicate r.val a) : ZMod m) = _
          rw [countBy_natCast, subsequenceWeight_append]
          have he : ((prefixSuffixCuts (a :: v)).map fun p => f p w) =
              (cuts.map fun p => f p.val w) :=
            (List.attach_map_val (l := prefixSuffixCuts (a :: v)) (f := fun p => f p w)).symm
          rw [← he]
          congr 1
          apply List.map_congr_left
          intro p _
          simp only [f, subsequenceCount, countBy_natCast]
        exact (congrArg (FibersAtMost 1 LP) (funext e)).mpr
          (FibersAtMost.listSum hLP hD cuts (fun p => f p.val) (fun p _ => hF p.val p.property))
      intro r
      have eq : labeledFiber L (fun w => (subsequenceCount (a :: v) w : ZMod m)) r =
          ⨆ i : Fin m, labeledFiber LP (F i) r * wordLanguage L (List.replicate i.val a) := by
        ext w
        rw [mem_labeledFiber, Language.mem_iSup]
        constructor
        · rintro ⟨p, hp, he⟩
          obtain ⟨ps, i, e⟩ := exists_packetization a hm p
          rw [e, wordLanguage_append, wordLanguage_flatten_map] at hp
          obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hp
          refine ⟨i, x, ⟨ps, hx, ?_⟩, y, hy, rfl⟩
          change (subsequenceCount (a :: v) (ps.flatMap g ++ List.replicate i.val a) : ZMod m) = r
          rwa [← e]
        · rintro ⟨i, x, ⟨ps, hx, he⟩, y, hy, rfl⟩
          refine ⟨ps.flatMap g ++ List.replicate i.val a, ?_, he⟩
          rw [wordLanguage_append, wordLanguage_flatten_map]
          exact Language.append_mem_mul hx hy
      rw [eq]
      exact AtMost.iSup fun i => (hRem i r).mul ((atMost_wordLanguage h0 _).mono (by decide))

end StarHeight
