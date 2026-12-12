module

public import StarHeight.Overlap

/-! A long common segment forces the same primitive root and the same phase. -/

@[expose] public section
open scoped Computability
open List OAI.GeneralizedStarHeight.PeriodicTemplates
namespace StarHeight.Sync
variable {α : Type*} {u x y z : List α} {B X : Language α} {k R N : ℕ}
  {S : Set (List α)}

theorem primitive_rotate (h : IsPrimitiveWord x) (n : ℕ) : IsPrimitiveWord (x.rotate n) := by
  refine ⟨fun e => h.1 (rotate_eq_nil_iff.mp e),?_⟩
  intro i hi hi' e
  rw [length_rotate] at hi'
  apply h.2 i hi hi'
  apply rotate_injective n
  change (x.rotate i).rotate n = x.rotate n
  rw [rotate_rotate,Nat.add_comm,← rotate_rotate]
  exact e

private theorem primitive_power (h : IsPrimitiveWord x) (e : x = wordPower y k) : x = y := by
  match k with
  | 0 => exact (h.1 e).elim
  | 1 => exact e.trans (wordPower_one _)
  | k+2 => exact ((isPrimitiveWord_iff_wordPower _ |>.mp h).2 y (k+2) (by omega) e).elim

theorem primitive_comm (hx : IsPrimitiveWord x) (hy : IsPrimitiveWord y) (e : x ++ y = y ++ x) :
    x = y := by
  obtain ⟨u,_,_,hx',hy'⟩ := append_comm_exists_wordPower _ _ e
  exact (primitive_power hx hx').trans (primitive_power hy hy').symm

private theorem slide (a b : List α) (n : ℕ) :
    wordPower (a ++ b) n ++ a = a ++ wordPower (b ++ a) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [wordPower_add,wordPower_one,append_assoc,append_assoc,
      ← append_assoc _ a,ih]
    simp [wordPower_add]

theorem alignment (hz : IsPrimitiveWord z) (hy : IsPrimitiveWord y)
    (hR : 0 < R) (h : u ++ wordPower y k <+: wordPower z R)
    (hl : z.length + y.length ≤ (wordPower y k).length) :
    z.IsRotated y ∧ (z = y → ∃ i, u = wordPower z i) := by
  obtain ⟨i,a,⟨b,rfl⟩,he⟩ := prefix_repeat ((prefix_append _ _).trans h)
  subst u
  let t := b ++ a
  have hpre : wordPower y k <+: wordPower t R := by
    have h' := h.trans (prefix_append _ (wordPower (a++b) i ++ a))
    rw [← append_assoc (wordPower _ R), wordPower_comm _ R i,
      append_assoc (wordPower _ i) (wordPower _ R),slide a b R,← append_assoc _ a] at h'
    exact (prefix_append_right_inj _).mp h'
  have ht : IsPrimitiveWord t := by
    simpa only [rotate_append_length_eq,t] using primitive_rotate hz a.length
  have lent : t.length = (a++b).length := by simp [t,Nat.add_comm]
  have hty : t = y := by
    apply primitive_comm ht hy
    apply wordPower_comm_of_commonPeriod (w := wordPower y k)
    · exact prefix_of_prefix_length_le (prefix_wordPower hR) hpre (by omega)
    · apply prefix_wordPower
      by_contra! hk
      have := List.length_pos_of_ne_nil hz.1
      have hk' : k = 0 := by omega
      rw [hk',wordPower_zero,length_nil] at hl
      omega
    · exact (wordPower_period t R).infix (show wordPower y k <:+: wordPower t R by
        obtain ⟨v,hv⟩ := hpre; exact ⟨[],v,hv⟩)
    · exact wordPower_period _ _
    · omega
  refine ⟨⟨a.length,(rotate_append_length_eq a b).trans hty⟩,?_⟩
  intro he
  by_cases ha : a = []
  · exact ⟨i,by simp [ha]⟩
  by_cases hb : b = []
  · exact ⟨i+1,by simp [hb,wordPower_add]⟩
  have hle : a.length < (a++b).length := by simp [List.length_pos_of_ne_nil hb]
  exact (hz.2 _ (List.length_pos_of_ne_nil ha) hle
    ((rotate_append_length_eq a b).trans (hty.trans he.symm))).elim

/-- Two boundaries separated by one period force a return after one period. -/
theorem common_cut (hb : IsPrefixCode B) (hu : u ∈ B∗) (hxu : x ++ u ∈ B∗)
    (hpre : u <+: wordPower x k) (hxk : wordPower x k ∈ B∗) : x ∈ B∗ := by
  obtain ⟨t,ht⟩ := hpre
  have ht' : t ∈ B∗ := hb.cancel_star hu (ht.symm ▸ hxk)
  have h := mem_star_append hxu ht'
  rw [append_assoc,ht] at h
  apply hb.cancel_star hxk
  simpa only [wordPower_one] using
    ((wordPower_comm x 1 k) ▸ (show wordPower x 1 ++ wordPower x k ∈ B∗ by simpa using h))

structure Roots (S : Set (List α)) (B : Language α) : Prop where
  prim : ∀ z ∈ S, IsPrimitiveWord z
  code : ∀ z ∈ S, z ∈ B∗
  unique : ∀ z ∈ S, ∀ y ∈ S, z.IsRotated y → z = y

private theorem contained {a b c d w : List α}
    (hab : a ++ b <+: w) (hcd : c ++ d <+: w) (hl : a.length ≤ c.length)
    (hr : (c ++ d).length ≤ a.length + b.length) :
    ∃ v, c = a ++ v ∧ v ++ d <+: b := by
  have hac := prefix_of_prefix_length_le ((prefix_append _ _).trans hab)
    ((prefix_append _ _).trans hcd) hl
  obtain ⟨v,rfl⟩ := hac
  have h := prefix_of_prefix_length_le hcd hab (by simpa only [length_append] using hr)
  rw [append_assoc] at h
  exact ⟨v,rfl,(prefix_append_right_inj _).mp h⟩

private theorem star_power (h : z ∈ B∗) (n : ℕ) : wordPower z n ∈ B∗ := by
  induction n with
  | zero => exact Language.nil_mem_kstar _
  | succ n ih =>
    rw [wordPower_add,wordPower_one]
    exact mem_star_append ih h

private theorem long_shift (hb : IsPrefixCode B) (hroot : Roots S B)
    (hR : 2 ≤ R) (hn : x ∉ B∗) (hx : wordPower x k ∈ B∗)
    (hu : u ∈ B∗) (hz : z ∈ S) (hpre : u ++ wordPower z R <+: wordPower x k)
    (hmin : ∀ y ∈ S, ∀ j, Witness B {y} R (wordPower x j) → z.length ≤ y.length)
    (p y : List α) (m : ℕ) (hp : p ∈ B∗) (hy : y ∈ S)
    (hw : p ++ wordPower y m <+: wordPower x (k+k)) (hl : (x ++ u).length ≤ p.length)
    (hr : (p ++ wordPower y m).length ≤ (x ++ u).length + R*z.length) :
    m ≠ R ∧ (wordPower y m).length < z.length + y.length := by
  have hk : 0 < k := by
    have hl' := hpre.length_le
    have hz' := List.length_pos_of_ne_nil (hroot.prim z hz).1
    rw [length_append,length_wordPower,length_wordPower] at hl'
    have : 0 < R*z.length := Nat.mul_pos (by omega) hz'
    by_contra! h
    rw [show k = 0 by omega,zero_mul] at hl'
    omega
  have hpre' : (x ++ u) ++ wordPower z R <+: wordPower x (k+k) := by
    rw [append_assoc]
    have hh := (prefix_append_right_inj x).mpr hpre
    refine List.IsPrefix.trans ?_ (wordPower_isPrefix_wordPower x (show 1+k ≤ k+k by omega))
    rwa [wordPower_add,wordPower_one]
  obtain ⟨v,rfl,hv⟩ := contained hpre' hw hl (by rwa [length_wordPower])
  have hsmall : (wordPower y m).length < z.length + y.length := by
    by_contra! hg
    obtain ⟨hrot,hph⟩ := alignment (hroot.prim z hz) (hroot.prim y hy) (by omega) hv hg
    obtain ⟨i,rfl⟩ := hph (hroot.unique z hz y hy hrot)
    have hp' := (prefix_append _ _).trans hv
    rw [append_assoc] at hp
    exact hn (common_cut hb (mem_star_append hu (star_power (hroot.code _ hz) i)) hp
      (((prefix_append_right_inj u).mpr hp').trans hpre) hx)
  refine ⟨fun he => ?_,hsmall⟩
  subst m
  have hm := hmin y hy _ ⟨_,hp,y,rfl,hw⟩
  rw [length_wordPower] at hsmall
  have := Nat.mul_le_mul_right y.length hR
  omega

theorem star_root (hx : x ≠ []) (hy : IsPrimitiveWord y)
    (he : wordPower x k = wordPower y N) (hk : 0 < k) : ∃ i, x = wordPower y i := by
  have hN : 0 < N := by
    by_contra! h
    have hl := congrArg List.length he
    rw [length_wordPower,length_wordPower,show N = 0 by omega,zero_mul] at hl
    exact (Nat.mul_pos hk (length_pos_of_ne_nil hx)).ne' hl
  let n := x.length + y.length
  have hn : 0 < n := Nat.add_pos_left (length_pos_of_ne_nil hx) _
  have hlong : wordPower x (k*n) = wordPower y (N*n) := by
    rw [← wordPower_mul,he,wordPower_mul]
  have hp := wordPower_period y (N*n)
  have hpy := prefix_wordPower (u := y) (Nat.mul_pos hN hn)
  rw [← hlong] at hp hpy
  have hlen : n ≤ (wordPower x (k*n)).length := by
    rw [length_wordPower]
    exact (Nat.le_mul_of_pos_left n hk).trans
      (Nat.le_mul_of_pos_right _ (length_pos_of_ne_nil hx))
  have hcomm := wordPower_comm_of_commonPeriod
    (prefix_wordPower (u := x) (Nat.mul_pos hk hn)) hpy (wordPower_period _ _) hp hlen
  obtain ⟨v,i,j,hx',hy'⟩ := append_comm_exists_wordPower _ _ hcomm
  exact ⟨i,by rw [primitive_power hy hy']; exact hx'⟩

theorem Control.root_mem (h : Control B S R X y N) (hb : IsPrefixCode B)
    (hroot : Roots S B) (hy : IsPrimitiveWord y) (hy' : y ∈ X)
    (hR : 2 ≤ R) (hn : 2*N < R)
    (hk : 0 < k) (hw : wordPower x k ∈ X∗) : x ∈ B∗ := by
  classical
  by_contra hx
  have hne : x ≠ [] := by rintro rfl;exact hx (Language.nil_mem_kstar _)
  rcases h.choice with hfix | hvar
  · have he : X = {y} := by
      apply Language.ext; intro a
      exact ⟨hfix a,fun (e : a = y) => e.symm ▸ hy'⟩
    rw [he] at hw
    obtain ⟨_,heq⟩ := (singleton_star _ _).mp hw
    obtain ⟨i,rfl⟩ := star_root hne hy heq hk
    exact hx (star_power (h.sub hy') i)
  let Occurs (n : ℕ) := ∃ z ∈ S, z.length = n ∧ ∃ j, Witness B {z} R (wordPower x j)
  have ho : ∃ n, Occurs n := by
    obtain ⟨l,he,hl⟩ := Language.mem_kstar.mp hw
    cases l with
    | nil => exact (hne (((prefix_wordPower hk).eq_of_length_le (by rw [he];simp)).trans he)).elim
    | cons a l =>
      obtain ⟨p,hp,z,hz,hh⟩ := hvar a (hl _ (by simp))
      exact ⟨_,z,hz,rfl,k,p,hp,z,rfl,he.symm ▸ hh.trans (prefix_append _ _)⟩
  obtain ⟨z,hz,hz',j,p,hp,z',heq,hpre⟩ := Nat.find_spec ho
  change z' = z at heq
  subst z'
  have hmin : ∀ y ∈ S, ∀ j, Witness B {y} R (wordPower x j) → z.length ≤ y.length := by
    intro y hy j h
    rw [hz']
    exact Nat.find_min' ho ⟨y,hy,rfl,j,h⟩
  let q := k*(j+1)
  have hq : 0 < q := Nat.mul_pos hk (by omega)
  have hpq := hpre.trans (wordPower_isPrefix_wordPower x (show j ≤ q from
    le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ hk)))
  have hqX : wordPower x q ∈ X∗ := by
    rw [show q = k*(j+1) from rfl,← wordPower_mul]
    exact star_power hw _
  have hqB : wordPower x q ∈ B∗ :=
    ((kstar_mono h.sub).trans_eq (kstar_idem _) : X∗ ≤ B∗) hqX
  let J : Window B S R :=
    ⟨wordPower x (q+q),(x++p).length,(x++p).length + R*z.length,z.length,
      length_pos_of_ne_nil (hroot.prim _ hz).1,rfl,long_shift hb hroot hR hx hqB hp hz hpq hmin⟩
  have hlen : J.hi ≤ J.w.length := by
    have hl := hpq.length_le
    rw [length_append,length_wordPower,length_wordPower] at hl
    change (x++p).length + R*z.length ≤ (wordPower x (q+q)).length
    rw [length_append,length_wordPower,Nat.add_mul]
    have := Nat.le_mul_of_pos_left x.length hq
    omega
  have hJ : J.w ∈ X∗ := by
    change wordPower x (q+q) ∈ _
    rw [wordPower_add]
    exact mem_star_append hqX hqX
  have hh := h.var_star hvar J [] J.w (Language.nil_mem_kstar _) hJ List.prefix_rfl
  have hwidth := J.width
  have hgap := Nat.mul_lt_mul_of_pos_right hn J.pos
  rw [Nat.mul_assoc, two_mul] at hgap
  simp only [Window.cost,nil_append,length_nil] at hh
  omega

end StarHeight.Sync
