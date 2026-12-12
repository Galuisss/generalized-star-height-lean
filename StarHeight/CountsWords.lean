module

public import StarHeight.CountsPrimitive

/-! Word equations used to test whether grouped codewords are primitive. -/

@[expose] public section

open List OAI.GeneralizedStarHeight.PeriodicTemplates

namespace StarHeight

variable {α : Type*}

theorem wordPower_comm (w : List α) (i j : ℕ) :
    wordPower w i ++ wordPower w j = wordPower w j ++ wordPower w i := by
  rw [← wordPower_add, ← wordPower_add, Nat.add_comm]

theorem wordPower_reverse (w : List α) (i : ℕ) :
    (wordPower w i).reverse = wordPower w.reverse i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [wordPower_add, wordPower_one, List.reverse_append, ih]
    exact (wordPower_one w.reverse ▸ wordPower_comm w.reverse 1 i)

theorem prefix_wordPower {u : List α} {n : ℕ} (hn : 0 < n) :
    u <+: wordPower u n := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [Nat.succ_eq_add_one, Nat.add_comm, wordPower_add, wordPower_one]
  exact List.prefix_append _ _

theorem wordPower_isPrefix_wordPower (u : List α) {i j : ℕ} (h : i ≤ j) :
    wordPower u i <+: wordPower u j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨wordPower u d, (wordPower_add _ _ _).symm⟩

/-- Commuting words are powers of a common word. -/
theorem append_comm_exists_wordPower (x y : List α) (e : x ++ y = y ++ x) :
    ∃ u i j, x = wordPower u i ∧ y = wordPower u j := by
  by_cases hx : x = []
  · exact ⟨y, 0, 1, hx, (wordPower_one _).symm⟩
  by_cases hy : y = []
  · exact ⟨x, 1, 0, (wordPower_one _).symm, hy⟩
  have hP := List.prefix_or_prefix_of_prefix (List.prefix_append x y)
    (show y <+: x ++ y from ⟨x, e.symm⟩)
  rcases hP with ⟨t, h⟩ | ⟨t, h⟩
  · rw [← h] at e ⊢
    have ht : x ++ t = t ++ x := List.append_cancel_left (by
      simpa only [List.append_assoc] using e)
    obtain ⟨u, i, j, h₁, h₂⟩ := append_comm_exists_wordPower x t ht
    exact ⟨u, i, i + j, h₁, by rw [h₁, h₂, wordPower_add]⟩
  · rw [← h] at e ⊢
    have ht : t ++ y = y ++ t := List.append_cancel_left (by
      simpa only [List.append_assoc] using e)
    obtain ⟨u, i, j, h₁, h₂⟩ := append_comm_exists_wordPower t y ht
    exact ⟨u, j + i, j, by rw [h₁, h₂, wordPower_add], h₂⟩
termination_by x.length + y.length
decreasing_by
  · have hl := congrArg List.length h
    have hpos := List.length_pos_of_ne_nil hx
    simp only [List.length_append] at hl
    omega
  · have hl := congrArg List.length h
    have hpos := List.length_pos_of_ne_nil hy
    simp only [List.length_append] at hl
    omega

/-- The cyclic-shift definition of primitivity agrees with exclusion of proper powers. -/
theorem isPrimitiveWord_iff_wordPower (u : List α) :
    IsPrimitiveWord u ↔ u ≠ [] ∧ ∀ v k, 2 ≤ k → u ≠ wordPower v k := by
  constructor
  · rintro ⟨hu, hp⟩
    refine ⟨hu, ?_⟩
    intro v k hk he
    have hv : v ≠ [] := by
      intro eq
      apply hu
      simp [he, eq, wordPower_replicate]
    have hvk : v.length < u.length := by
      have hlen := List.length_pos_of_ne_nil hv
      rw [he, length_wordPower]
      nlinarith
    apply hp v.length (List.length_pos_of_ne_nil hv) hvk
    have he' : u = v ++ wordPower v (k - 1) := by
      rw [he]
      calc
        wordPower v k = wordPower v (1 + (k - 1)) := by congr 1; omega
        _ = v ++ wordPower v (k - 1) := by rw [wordPower_add, wordPower_one]
    calc
      u.rotate v.length = wordPower v (k - 1) ++ v := by
        rw [he', List.rotate_append_length_eq]
      _ = wordPower v (k - 1 + 1) := by rw [wordPower_add, wordPower_one]
      _ = u := by rw [he, show k - 1 + 1 = k by omega]
  · rintro ⟨hu, hp⟩
    refine ⟨hu, ?_⟩
    intro k hk hku hr
    let a := u.take k
    let b := u.drop k
    have hab : a ++ b = u := List.take_append_drop _ _
    have hcomm : a ++ b = b ++ a := by
      rw [hab, ← List.rotate_eq_drop_append_take hku.le, hr]
    obtain ⟨v, i, j, ha, hb⟩ := append_comm_exists_wordPower a b hcomm
    have hla : a.length = k := by simp [a, Nat.min_eq_left hku.le]
    have hlb : b.length = u.length - k := by simp [b]
    have hi : 0 < i := by
      by_contra h
      have : i = 0 := by omega
      rw [this, wordPower_zero] at ha
      simp [ha] at hla
      omega
    have hj : 0 < j := by
      by_contra h
      have : j = 0 := by omega
      rw [this, wordPower_zero] at hb
      simp [hb] at hlb
      omega
    exact hp v (i + j) (by omega) (by rw [← hab, ha, hb, wordPower_add])

private theorem prefix_infix {a b : List α} (h : a <+: b) : a <:+: b := by
  obtain ⟨v, rfl⟩ := h
  exact ⟨[], v, rfl⟩

theorem wordPower_comm_of_commonPeriod {w x y : List α}
    (hx : x <+: w) (hy : y <+: w)
    (hpx : w.HasPeriod x.length) (hpy : w.HasPeriod y.length)
    (hl : x.length + y.length ≤ w.length) :
    x ++ y = y ++ x := by
  by_cases hxn : x = []
  · simp [hxn]
  by_cases hyn : y = []
  · simp [hyn]
  let d := x.length.gcd y.length
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (List.length_pos_of_ne_nil hxn)
  have hg := hpx.gcd hpy (by omega)
  let r := w.take d
  have hrx : r <+: x := List.prefix_of_prefix_length_le (List.take_prefix _ _) hx (by
    simp only [r, List.length_take]; exact (Nat.min_le_left _ _).trans (Nat.gcd_le_left _
      (List.length_pos_of_ne_nil hxn)))
  have hry : r <+: y := List.prefix_of_prefix_length_le (List.take_prefix _ _) hy (by
    simp only [r, List.length_take]; exact (Nat.min_le_left _ _).trans (Nat.gcd_le_right _
      (List.length_pos_of_ne_nil hyn)))
  have hrl : r.length = d := by
    rw [List.length_take, Nat.min_eq_left]
    exact (Nat.gcd_le_left _ (List.length_pos_of_ne_nil hxn)).trans hx.length_le
  have hr : r ≠ [] := by
    intro e
    simp [e] at hrl
    omega
  have hxr : x = wordPower r (x.length / d) := by
    rw [← hrl]
    apply period_wordPower_eq hr hrx
    · rw [hrl]
      exact hg.infix (prefix_infix hx)
    · rw [hrl]
      exact Nat.gcd_dvd_left _ _
  have hyr : y = wordPower r (y.length / d) := by
    rw [← hrl]
    apply period_wordPower_eq hr hry
    · rw [hrl]
      exact hg.infix (prefix_infix hy)
    · rw [hrl]
      exact Nat.gcd_dvd_right _ _
  conv_lhs => rw [hxr, hyr]
  conv_rhs => rw [hyr, hxr]
  exact wordPower_comm _ _ _

private theorem wordPower_comm_roots {x y : List α} {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (he : wordPower x i ++ wordPower y j = wordPower y j ++ wordPower x i) :
    x ++ y = y ++ x := by
  by_cases hx : x = []
  · simp [hx]
  by_cases hy : y = []
  · simp [hy]
  obtain ⟨u, a, b, ha, hb⟩ := append_comm_exists_wordPower _ _ he
  let w := wordPower u (a * (x.length + y.length) + b * (x.length + y.length))
  have hwx : wordPower x (i * (x.length + y.length)) <+: w := by
    rw [← wordPower_mul, ha, wordPower_mul]
    exact wordPower_isPrefix_wordPower _ (by omega)
  have hwy : wordPower y (j * (x.length + y.length)) <+: w := by
    rw [← wordPower_mul, hb, wordPower_mul]
    exact wordPower_isPrefix_wordPower _ (by omega)
  let l := x.length + y.length
  have hlx : l ≤ (wordPower x (i * l)).length := by
    rw [length_wordPower]
    have hxl := List.length_pos_of_ne_nil hx
    exact Nat.le_mul_of_pos_right _ hxl |>.trans' (Nat.le_mul_of_pos_left _ hi)
  have hly : l ≤ (wordPower y (j * l)).length := by
    rw [length_wordPower]
    have hyl := List.length_pos_of_ne_nil hy
    exact Nat.le_mul_of_pos_right _ hyl |>.trans' (Nat.le_mul_of_pos_left _ hj)
  let v := w.take l
  have hvl : v.length = l := by
    exact (List.length_take ..).trans (Nat.min_eq_left (hlx.trans hwx.length_le))
  have hpre (t : List α) (k : ℕ) (hp : wordPower t k <+: w)
      (hh : l ≤ (wordPower t k).length) : v <+: wordPower t k :=
    List.prefix_of_prefix_length_le (List.take_prefix _ _) hp (hvl ▸ hh)
  have hpX := hpre x _ hwx hlx
  have hpY := hpre y _ hwy hly
  apply wordPower_comm_of_commonPeriod
    (List.prefix_of_prefix_length_le (prefix_wordPower (Nat.mul_pos hi (by
      have := List.length_pos_of_ne_nil hx; omega))) hpX (by omega))
    (List.prefix_of_prefix_length_le (prefix_wordPower (Nat.mul_pos hj (by
      have := List.length_pos_of_ne_nil hy; omega))) hpY (by omega))
    ((wordPower_period _ _).infix (prefix_infix hpX))
    ((wordPower_period _ _).infix (prefix_infix hpY))
  exact hvl.ge


private theorem wordPower_comm_of_comm {x y : List α} (h : x ++ y = y ++ x) (i j : ℕ) :
    wordPower x i ++ wordPower y j = wordPower y j ++ wordPower x i := by
  obtain ⟨r, a, b, rfl, rfl⟩ := append_comm_exists_wordPower _ _ h
  simp only [wordPower_mul]
  exact wordPower_comm _ _ _

private theorem wordPower_reverse_eq {x y z : List α} {a b c : ℕ}
    (he : wordPower x a ++ wordPower y b = wordPower z c) :
    wordPower y.reverse b ++ wordPower x.reverse a = wordPower z.reverse c := by
  simpa only [List.reverse_append, wordPower_reverse] using congrArg List.reverse he

private theorem ls_long_prefix (x y z : List α) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : wordPower x a ++ wordPower y b = wordPower z c)
    (hlen : x.length + z.length ≤ a * x.length) :
    x ++ y = y ++ x := by
  have hX : wordPower x a <+: wordPower z c := ⟨_, he⟩
  have hpx : x <+: wordPower x a := prefix_wordPower ha
  have hpz : z <+: wordPower x a :=
    List.prefix_of_prefix_length_le (prefix_wordPower hc) hX (by rw [length_wordPower]; omega)
  have hxz : x ++ z = z ++ x :=
    wordPower_comm_of_commonPeriod hpx hpz (wordPower_period _ _)
      ((wordPower_period _ _).infix (prefix_infix hX)) (by rwa [length_wordPower])
  apply wordPower_comm_roots ha hb
  have hpow := wordPower_comm_of_comm hxz a c
  rw [← he] at hpow
  apply List.append_cancel_left (as := wordPower x a)
  simpa only [List.append_assoc] using hpow

private theorem ls_cube (x y z : List α) {b : ℕ}
    (hy : y ≠ []) (hb : 0 < b) (hyx : y.length ≤ x.length)
    (hxz : x.length < z.length) (hzx : z.length ≤ 2 * x.length)
    (he : x ++ x ++ wordPower y b = z ++ z ++ z) :
    x ++ y = y ++ x := by
  let Y := wordPower y b
  change x ++ x ++ Y = z ++ z ++ z at he
  have hpreX : x ++ x <+: z ++ z ++ z := ⟨Y, he⟩
  have hpreZ : z <+: z ++ z ++ z := ⟨z ++ z, by simp [List.append_assoc]⟩
  have hpZ : z <+: x ++ x :=
    List.prefix_of_prefix_length_le hpreZ hpreX (by simp; omega)
  have hpX : x <+: z :=
    List.prefix_of_prefix_length_le (List.prefix_append x x) hpZ hxz.le
  obtain ⟨u, hu⟩ := hpX
  obtain ⟨w, hw⟩ := hpZ
  have hxu : x = u ++ w := List.append_cancel_left (as := x) (by
    calc
      x ++ x = z ++ w := hw.symm
      _ = x ++ (u ++ w) := by rw [← hu, List.append_assoc])
  have hpreXX : x ++ x <+: z ++ z :=
    List.prefix_of_prefix_length_le hpreX (List.prefix_append (z ++ z) z) (by simp; omega)
  have hpW : w <+: z := (List.prefix_append_right_inj z).mp (hw ▸ hpreXX)
  have hwlen : w.length ≤ x.length := by
    have hl := congrArg List.length hxu
    simp only [List.length_append] at hl
    omega
  obtain ⟨v, hv⟩ := List.prefix_of_prefix_length_le hpW ⟨u, hu⟩ hwlen
  have heZ : z = w ++ (v ++ u) := by rw [← hu, ← hv, List.append_assoc]
  have heY : Y = v ++ u ++ z := by
    have e : w ++ Y = z ++ z := List.append_cancel_left (as := z) (by
      simpa only [← hw, List.append_assoc] using he)
    apply List.append_cancel_left (as := w)
    calc
      w ++ Y = z ++ z := e
      _ = w ++ (v ++ u ++ z) := by
        conv_lhs => rw (occs := [1]) [heZ]
        simp only [List.append_assoc]
  let S := u ++ w ++ v
  have hSx : S = u ++ x := by
    change u ++ w ++ v = u ++ x
    rw [List.append_assoc, hv]
  have hXS : S = x ++ v := by rw [hxu]
  have hSu : u <+: S := ⟨x, hSx.symm⟩
  have hSX : x <+: S := ⟨v, hXS.symm⟩
  have huper : S.HasPeriod u.length := by
    have htake : S.take u.length = u := by
      rw [hSx, List.take_append_of_le_length (by rfl)]
      simp
    rw [List.HasPeriod, htake]
    refine ⟨v, ?_⟩
    calc
      S ++ v = u ++ (x ++ v) := by rw [hSx, List.append_assoc]
      _ = u ++ S := by rw [← hXS]
  have hYper : S.HasPeriod y.length := by
    apply (wordPower_period y b).infix
    exact ⟨v, u, by
      change v ++ S ++ u = Y
      rw [heY, heZ]
      simp only [S, List.append_assoc]⟩
  let d := u.length.gcd y.length
  have hSper : S.HasPeriod d := huper.gcd hYper (by
    rw [hSx, List.length_append]
    omega)
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ (List.length_pos_of_ne_nil hy)
  have hdu : d ∣ u.length := Nat.gcd_dvd_left _ _
  have hdy : d ∣ y.length := Nat.gcd_dvd_right _ _
  have huPos : 0 < u.length := by
    have hl := congrArg List.length hu
    simp only [List.length_append] at hl
    omega
  have hule : d ≤ u.length := Nat.le_of_dvd huPos hdu
  have hdv : d ∣ v.length := by
    have hl₁ := congrArg List.length hxu
    have hl₂ := congrArg List.length hv
    simp only [List.length_append] at hl₁ hl₂
    have hl : v.length = u.length := by omega
    rwa [hl]
  have hdz : d ∣ z.length := by
    have hdl : d ∣ Y.length := by
      dsimp [Y]
      rw [length_wordPower]
      exact hdy.trans (Nat.dvd_mul_left _ _)
    rw [heY, List.length_append, List.length_append] at hdl
    exact (Nat.dvd_add_iff_right (Nat.dvd_add hdv hdu)).mpr hdl
  have hdx : d ∣ x.length := by
    have hl : z.length = x.length + u.length := by simpa using (congrArg List.length hu).symm
    exact (Nat.dvd_add_iff_left hdu).mpr (hl ▸ hdz)
  let r := S.take d
  have hrlen : r.length = d :=
    (List.length_take ..).trans (Nat.min_eq_left (hule.trans hSu.length_le))
  have hrn : r ≠ [] := by intro h; simp [h] at hrlen; omega
  have hpower (p : List α) (hp : p <+: S) (hdp : d ∣ p.length) (hlen : d ≤ p.length) :
      p = wordPower r (p.length / d) := by
    rw [← hrlen]
    apply period_wordPower_eq hrn
    · exact List.prefix_of_prefix_length_le (List.take_prefix _ _) hp (by rwa [hrlen])
    · rw [hrlen]
      exact hSper.infix (prefix_infix hp)
    · rwa [hrlen]
  have hxp := hpower x hSX hdx (hule.trans (by
    have hl := congrArg List.length hxu
    simp only [List.length_append] at hl
    omega))
  have hup := hpower u hSu hdu hule
  have hecomm : x ++ u = u ++ x := by
    conv_lhs => rw [hxp, hup]
    conv_rhs => rw [hup, hxp]
    exact wordPower_comm _ _ _
  have hev : v = u := List.append_cancel_left (as := x) (by rw [← hXS, hecomm, hSx])
  let i := x.length / d
  let j := u.length / d
  change x = wordPower r i at hxp
  change u = wordPower r j at hup
  have hYpow : Y = wordPower r (j + j + (i + j)) := by
    rw [heY, hev, ← hu, hxp, hup]
    simp only [wordPower_add, List.append_assoc]
  apply wordPower_comm_roots (i := 1) (j := b) Nat.one_pos hb
  rw [wordPower_one]
  change x ++ Y = Y ++ x
  rw [hxp, hYpow]
  exact wordPower_comm _ _ _


/-- Lyndon–Schützenberger for words, with the long-overlap, cube and square cases. -/
theorem lyndonSchutzenberger (x y z : List α) (a b c : ℕ)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (he : wordPower x a ++ wordPower y b = wordPower z c) :
    x ++ y = y ++ x := by
  by_cases hxn : x = []
  · simp [hxn]
  by_cases hyn : y = []
  · simp [hyn]
  have hxl := List.length_pos_of_ne_nil hxn
  have hyl := List.length_pos_of_ne_nil hyn
  have habc : a * x.length + b * y.length = c * z.length := by
    simpa only [List.length_append, length_wordPower] using congrArg List.length he
  have ha' : 0 < a := by omega
  have hb' : 0 < b := by omega
  have hc' : 0 < c := by omega
  by_cases hor : a * x.length < b * y.length
  · have h := lyndonSchutzenberger y.reverse x.reverse z.reverse b a c hb ha hc
      (wordPower_reverse_eq he)
    apply List.reverse_injective
    simpa using h
  by_cases hlongX : x.length + z.length ≤ a * x.length
  · exact ls_long_prefix x y z ha' hb' hc' he hlongX
  by_cases hlongY : y.length + z.length ≤ b * y.length
  · apply List.reverse_injective
    simp only [List.reverse_append]
    exact ls_long_prefix y.reverse x.reverse z.reverse hb' ha' hc' (wordPower_reverse_eq he)
      (by simpa only [List.length_reverse] using hlongY)
  have hxa : 2 * x.length ≤ a * x.length := Nat.mul_le_mul_right _ ha
  have hyb : 2 * y.length ≤ b * y.length := Nat.mul_le_mul_right _ hb
  have hxz : x.length < z.length := by omega
  have hyz : y.length < z.length := by omega
  have hcz : c ≤ 3 := by
    by_contra h
    have h4 : 4 * z.length ≤ c * z.length := Nat.mul_le_mul_right _ (by omega)
    omega
  have hzpre : z <+: wordPower x a :=
    List.prefix_of_prefix_length_le (prefix_wordPower hc') ⟨wordPower y b, he⟩ (by
      rw [length_wordPower]
      have h2 : 2 * z.length ≤ c * z.length := Nat.mul_le_mul_right _ hc
      omega)
  rcases (show c = 3 ∨ c = 2 by omega) with rfl | rfl
  · have ha2 : a = 2 := by
      by_contra hn
      have h3 : 3 * x.length ≤ a * x.length := Nat.mul_le_mul_right _ (by omega)
      omega
    have hyx : y.length ≤ x.length := by rw [ha2] at hor; omega
    have hzx : z.length ≤ 2 * x.length := by
      simpa only [length_wordPower, ha2] using hzpre.length_le
    apply ls_cube x y z hyn hb' hyx hxz hzx
    simpa only [ha2, show (2 : ℕ) = 1 + 1 by decide, show (3 : ℕ) = (1 + 1) + 1 by decide,
      wordPower_add, wordPower_one] using he
  · have hprefix : wordPower x (a - 1) <+: z :=
      List.prefix_of_prefix_length_le (wordPower_isPrefix_wordPower x (by omega)) hzpre (by
        rw [length_wordPower, Nat.sub_mul, Nat.one_mul]
        omega)
    obtain ⟨u, hu⟩ := hprefix
    obtain ⟨w, hw⟩ := hzpre
    have hxaEq : wordPower x a = wordPower x (a - 1) ++ x := by
      conv_lhs => rw [← show a - 1 + 1 = a by omega, wordPower_add, wordPower_one]
    have hxuw : x = u ++ w := List.append_cancel_left (as := wordPower x (a - 1)) (by
      calc
        wordPower x (a - 1) ++ x = wordPower x a := hxaEq.symm
        _ = z ++ w := hw.symm
        _ = wordPower x (a - 1) ++ (u ++ w) := by rw [← hu, List.append_assoc])
    have hzwy : z = w ++ wordPower y b :=
      List.append_cancel_left (as := z) (by
        rw [show wordPower z 2 = z ++ z by
          simpa only [wordPower_one] using (wordPower_add z 1 1)] at he
        simpa only [← hw, List.append_assoc] using he.symm)
    have hrot (k : ℕ) :
        w ++ wordPower (u ++ w) k ++ u = wordPower (w ++ u) (k + 1) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [wordPower_add (u ++ w) k 1, wordPower_one,
          wordPower_add (w ++ u) (k + 1) 1, wordPower_one, ← ih]
        simp only [List.append_assoc]
    have H : wordPower w 2 ++ wordPower y b = wordPower (w ++ u) a := by
      calc
        wordPower w 2 ++ wordPower y b = w ++ (w ++ wordPower y b) := by
          simpa only [wordPower_one, List.append_assoc] using
            congrArg (· ++ wordPower y b) (wordPower_add w 1 1)
        _ = w ++ z := by rw [hzwy]
        _ = w ++ wordPower (u ++ w) (a - 1) ++ u := by
          rw [← hu, hxuw, List.append_assoc]
        _ = wordPower (w ++ u) a := by rw [hrot, show a - 1 + 1 = a by omega]
    have hwy := lyndonSchutzenberger w y (w ++ u) 2 b a (by decide) hb ha H
    have hwxy : (w ++ u).length < z.length := by
      have hl := congrArg List.length hxuw
      simp only [List.length_append] at hl ⊢
      omega
    have hwu : w ++ (w ++ u) = (w ++ u) ++ w := by
      apply wordPower_comm_roots (i := 1) (j := a) Nat.one_pos ha'
      rw [wordPower_one, ← H]
      have hcommWY := wordPower_comm_of_comm hwy 1 b
      rw [wordPower_one] at hcommWY
      have hpow := wordPower_comm w 1 2
      rw [wordPower_one] at hpow
      calc
        w ++ (wordPower w 2 ++ wordPower y b) = (w ++ wordPower w 2) ++ wordPower y b :=
          (List.append_assoc _ _ _).symm
        _ = (wordPower w 2 ++ w) ++ wordPower y b := by rw [hpow]
        _ = (wordPower w 2 ++ wordPower y b) ++ w := by simp only [List.append_assoc, hcommWY]
    have hywu : y ++ (w ++ u) = (w ++ u) ++ y := by
      apply wordPower_comm_roots (i := 1) (j := a) Nat.one_pos ha'
      rw [wordPower_one, ← H]
      have hcommWY := wordPower_comm_of_comm hwy.symm 1 2
      rw [wordPower_one] at hcommWY
      have hpow := wordPower_comm y 1 b
      rw [wordPower_one] at hpow
      calc
        y ++ (wordPower w 2 ++ wordPower y b) = (y ++ wordPower w 2) ++ wordPower y b :=
          (List.append_assoc _ _ _).symm
        _ = (wordPower w 2 ++ y) ++ wordPower y b := by rw [hcommWY]
        _ = (wordPower w 2 ++ wordPower y b) ++ y := by simp only [List.append_assoc, hpow]
    have hwu' : w ++ u = u ++ w := List.append_cancel_left (as := w) (by
      simpa only [List.append_assoc] using hwu)
    rw [hxuw, ← hwu']
    exact hywu.symm
termination_by z.length + b * y.length
decreasing_by
  · simpa only [List.length_reverse] using Nat.add_lt_add_left hor z.length
  · have hl := congrArg List.length hxuw
    simp only [List.length_append] at hl ⊢
    omega


/-- Extending a proper power on the left by powers of another proper power gives
at most one proper power when the underlying words do not commute. -/
theorem bad_extend_pow_unique (a b : List α) (ha : a ≠ []) (hb : b ≠ [])
    (hbad : ¬ IsPrimitiveWord a) (hab : a ++ b ≠ b ++ a)
    {i j : ℕ} (hi : ¬ IsPrimitiveWord (wordPower a i ++ b))
    (hj : ¬ IsPrimitiveWord (wordPower a j ++ b)) : i = j := by
  have improper (t : List α) (ht : t ≠ []) (h : ¬ IsPrimitiveWord t) :
      ∃ u k, 2 ≤ k ∧ t = wordPower u k := by
    classical
    rw [isPrimitiveWord_iff_wordPower] at h
    push Not at h
    exact h ht
  have h (i j : ℕ) (hij : i < j)
      (hi : ¬ IsPrimitiveWord (wordPower a i ++ b))
      (hj : ¬ IsPrimitiveWord (wordPower a j ++ b)) : False := by
    obtain ⟨u, k, hk, hak⟩ := improper a ha hbad
    obtain ⟨v, n, hn, hvi⟩ := improper _ (fun h => hb (List.append_eq_nil_iff.mp h).2) hi
    obtain ⟨w, l, hl, hwj⟩ := improper _ (fun h => hb (List.append_eq_nil_iff.mp h).2) hj
    have hk' : 2 ≤ k * (j - i) := by
      exact hk.trans (Nat.le_mul_of_pos_right _ (by omega))
    have he : wordPower u (k * (j - i)) ++ wordPower v n = wordPower w l := by
      rw [← wordPower_mul, ← hak, ← hvi, ← List.append_assoc, ← wordPower_add,
        show j - i + i = j by omega, hwj]
    have H := wordPower_comm_of_comm (lyndonSchutzenberger u v w _ _ _ hk' hn hl he) k n
    rw [← hak, ← hvi] at H
    apply hab
    apply List.append_cancel_left (as := wordPower a i)
    have hc : a ++ wordPower a i = wordPower a i ++ a := by
      simpa only [wordPower_one] using wordPower_comm a 1 i
    simpa only [← List.append_assoc, hc] using H
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact (h i j hlt hi hj).elim
  · exact heq
  · exact (h j i hgt hj hi).elim

open scoped Computability in
theorem IsPrefixCode.bad_packet_unique {P : Language α} (hP : IsPrefixCode P)
    (a b : Codeword P) (hne : a ≠ b) (ha : ¬ IsPrimitiveWord a.val)
    {i j : ℕ} (hi : ¬ IsPrimitiveWord (wordPower a.val i ++ b.val))
    (hj : ¬ IsPrimitiveWord (wordPower a.val j ++ b.val)) : i = j := by
  apply bad_extend_pow_unique _ _ _ _ ha _ hi hj
  · exact fun h => hP.nonempty (h ▸ a.property)
  · exact fun h => hP.nonempty (h ▸ b.property)
  · intro h
    have hp : a.val <+: a.val ++ b.val := List.prefix_append _ _
    have hq : b.val <+: a.val ++ b.val := ⟨a.val, h.symm⟩
    apply hne
    apply Subtype.ext
    exact (List.prefix_or_prefix_of_prefix hp hq).elim
      (fun e => hP.prefix_free a.property b.property e)
      (fun e => (hP.prefix_free b.property a.property e).symm)

end StarHeight
