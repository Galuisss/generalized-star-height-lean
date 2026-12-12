module

public import StarHeight.Pure
public import StarHeight.CountsTower

/-! Intersection of a parsed word with a window, measured by the clipped length
of its prefixes. All endpoints are physical word boundaries. -/

@[expose] public section
open scoped Computability
open List OAI.GeneralizedStarHeight.PeriodicTemplates

namespace StarHeight.Sync
variable {α : Type*} {B X Y : Language α} {R N M : ℕ} {S : Set (List α)}

structure Window (B : Language α) (S : Set (List α)) (R : ℕ) where
  w : List α
  lo : ℕ
  hi : ℕ
  unit : ℕ
  pos : 0 < unit
  width : hi = lo + R * unit
  ban : ∀ (p z : List α) (k : ℕ), p ∈ B∗ → z ∈ S → p ++ wordPower z k <+: w →
    lo ≤ p.length → (p ++ wordPower z k).length ≤ hi →
    k ≠ R ∧ (wordPower z k).length < unit + z.length

namespace Window
variable (J : Window B S R)

def cost (a : List α) := min J.hi (max J.lo a.length)

def Bounded (X : Language α) (n : ℕ) : Prop :=
  ∀ (p u : List α), p ∈ B∗ → u ∈ X → p ++ u <+: J.w →
    J.cost (p ++ u) ≤ J.cost p + n

def Inside (p u : List α) : Prop :=
  p ∈ B∗ ∧ p ++ u <+: J.w ∧ J.lo ≤ p.length ∧ (p ++ u).length ≤ J.hi

theorem Inside.left {J : Window B S R} {p u v} (h : J.Inside p (u ++ v)) :
    J.Inside p u := by
  obtain ⟨hp,hw,hl,hh⟩ := h
  rw [← append_assoc] at hw hh
  exact ⟨hp,(prefix_append _ _).trans hw,hl,(prefix_append _ _).length_le.trans hh⟩

theorem Inside.right {J : Window B S R} {p u v} (h : J.Inside p (u ++ v)) (hu : u ∈ B∗) :
    J.Inside (p ++ u) v := by
  obtain ⟨hp,hw,hl,hh⟩ := h
  rw [← append_assoc] at hw hh
  exact ⟨mem_star_append hp hu,hw,hl.trans (prefix_append _ _).length_le,hh⟩

variable {J}

theorem Bounded.length {p u} (h : J.Bounded X N) (hi : J.Inside p u) (hu : u ∈ X) :
    u.length ≤ N := by
  have hh := h p u hi.1 hu hi.2.1
  obtain ⟨_,_,hl,hr⟩ := hi
  unfold cost at hh
  rw [length_append] at hr hh
  omega

theorem Bounded.mono (h : J.Bounded X N) (hx : Y ≤ X) (hn : N ≤ M) : J.Bounded Y M :=
  fun p u hp hu hw => (h p u hp (hx hu) hw).trans (Nat.add_le_add_left hn _)

theorem Bounded.mul (h : J.Bounded X N) (k : J.Bounded Y M) (hx : X ≤ B∗) :
    J.Bounded (X * Y) (N+M) := by
  rintro p _ hp ⟨u,hu,v,hv,rfl⟩ hw
  change p ++ (u ++ v) <+: J.w at hw
  rw [← append_assoc] at hw
  have h₁ := h p u hp hu ((prefix_append _ _).trans hw)
  have h₂ := k _ v (mem_star_append hp (hx hu)) hv hw
  simpa only [append_assoc,Nat.add_assoc] using h₂.trans (Nat.add_le_add_right h₁ M)

private theorem last_partial (h : J.Bounded X N) (hx : X ≤ B∗)
    (p : List α) (l : List (List α)) (hp : p ∈ B∗) (hl : ∀ u ∈ l, u ∈ X)
    (hw : p ++ l.flatten <+: J.w) (hlo : J.lo ≤ p.length) (hhi : p.length ≤ J.hi) :
    ∃ u ∈ X∗, J.Inside p u ∧ J.cost (p ++ l.flatten) ≤ p.length + u.length + N := by
  induction l generalizing p with
  | nil => exact ⟨[],Language.nil_mem_kstar _,⟨hp,hw,hlo,by simpa⟩,
      by simp [cost,hlo]⟩
  | cons a l ih =>
    have ha := hl a (by simp)
    rw [flatten_cons,← append_assoc] at hw ⊢
    by_cases hend : (p ++ a).length ≤ J.hi
    · obtain ⟨u,hu,hi,hcost⟩ := ih _ (mem_star_append hp (hx ha))
        (fun y hy => hl y (mem_cons_of_mem _ hy)) hw (hlo.trans (prefix_append _ _).length_le) hend
      refine ⟨a ++ u,mem_star_append (mem_star_single ha) hu,
        ⟨hp,by rw [← append_assoc];exact hi.2.1,hlo,by rw [← append_assoc];exact hi.2.2.2⟩,?_⟩
      simpa only [length_append,Nat.add_assoc] using hcost
    · have hc := h p a hp ha ((prefix_append _ _).trans hw)
      exact ⟨[],Language.nil_mem_kstar _,⟨hp,by simpa using
        (prefix_append p (a ++ l.flatten)).trans (by rwa [← append_assoc]),hlo,by simpa⟩,
        by unfold cost at *; simp only [length_nil]; omega⟩

/-- Discard one partial factor at either end. The remaining factors lie fully inside. -/
theorem Bounded.star (h : J.Bounded X N) (hx : X ≤ B∗)
    (hm : ∀ p u, J.Inside p u → u ∈ X∗ → u.length ≤ M) :
    J.Bounded X∗ (N+M+N) := by
  rintro p _ hp ⟨l,rfl,hl⟩ hw
  induction l generalizing p with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (by simp)
    rw [flatten_cons,← append_assoc] at hw ⊢
    have hst := mem_star_append hp (hx ha)
    have htail := fun y hy => hl y (mem_cons_of_mem a hy)
    by_cases hbefore : (p ++ a).length < J.lo
    · have hh := ih _ hst htail hw
      unfold cost at *
      rw [length_append] at hbefore
      simp only [length_append] at *
      omega
    have hfirst := h p a hp ha ((prefix_append _ _).trans hw)
    by_cases hafter : J.hi < (p ++ a).length
    · unfold cost at *
      omega
    obtain ⟨u,hu,hi,hc⟩ := last_partial h hx _ l hst htail hw (by omega) (by omega)
    have hlen := hm _ u hi hu
    unfold cost at *
    omega

end Window

/-- In the presence of a cutoff, either the expansion is fixed or every realization
contains a full aligned run of an earlier skipped word. -/
def Witness (B : Language α) (S : Set (List α)) (R : ℕ) (w : List α) : Prop :=
  ∃ p ∈ B∗, ∃ z ∈ S, p ++ wordPower z R <+: w

structure Control (B : Language α) (S : Set (List α)) (R : ℕ)
    (X : Language α) (x : List α) (N : ℕ) : Prop where
  sub : X ≤ B∗
  choice : (∀ u ∈ X, u = x) ∨ ∀ u ∈ X, Witness B S R u
  bound : ∀ J : Window B S R, J.Bounded X (N * J.unit)

namespace Control
variable {x y : List α}

theorem one : Control B S R 1 [] 0 :=
  ⟨one_le_kstar,.inl fun _ => (Language.mem_one _).mp,
    fun _ p u _ hu _ => by rw [(Language.mem_one _).mp hu];simp⟩

theorem atom (h : x ∈ B) (hn : x.length ≤ N) : Control B S R {x} x N := by
  refine ⟨?_,.inl fun _ h => h,?_⟩
  · rintro _ (rfl : _ = x)
    exact mem_star_single h
  · rintro J p _ _ (rfl : _ = x) _
    have := hn.trans (Nat.le_mul_of_pos_right N J.pos)
    unfold Window.cost
    rw [length_append]
    omega

theorem mono (h : Control B S R X x N) (hm : N ≤ M) : Control B S R X x M :=
  ⟨h.sub,h.choice,fun J => (h.bound J).mono le_rfl (Nat.mul_le_mul_right _ hm)⟩

theorem mul (h : Control B S R X x N) (k : Control B S R Y y M) :
    Control B S R (X*Y) (x++y) (N+M) := by
  refine ⟨(mul_le_mul' h.sub k.sub).trans_eq (kstar_mul_kstar _),?_,?_⟩
  · rcases h.choice with hfix|hvar
    · rcases k.choice with kfix|kvar
      · left
        rintro _ ⟨a,ha,b,hb,rfl⟩
        rw [hfix a ha,kfix b hb]
      · right
        rintro _ ⟨a,ha,b,hb,rfl⟩
        obtain ⟨p,hp,z,hz,hpre⟩ := kvar b hb
        exact ⟨a ++ p,mem_star_append (h.sub ha) hp,z,hz,by
          rw [append_assoc]; exact (prefix_append_right_inj _).mpr hpre⟩
    · right
      rintro _ ⟨a,ha,b,hb,rfl⟩
      obtain ⟨p,hp,z,hz,hpre⟩ := hvar a ha
      exact ⟨p,hp,z,hz,hpre.trans (prefix_append _ _)⟩
  · intro J
    rw [Nat.add_mul]
    exact (h.bound J).mul (k.bound J) h.sub

theorem fixed_inside (h : Control B S R X x N) {J : Window B S R}
    {p u} (hi : J.Inside p u) (hu : u ∈ X) : u = x := by
  rcases h.choice with hf|hv
  · exact hf _ hu
  obtain ⟨q,hq,z,hz,t,rfl⟩ := hv u hu
  have hh := (hi.left.right hq)
  exact ((J.ban _ _ _ hh.1 hz hh.2.1 hh.2.2.1 hh.2.2.2).1 rfl).elim

theorem run_inside (h : Control B S R X x N) {J : Window B S R}
    {p u k} (hi : J.Inside p u) (hu : u ∈ X ^ k) : u = wordPower x k := by
  induction k generalizing p u with
  | zero => rw [pow_zero] at hu; exact hu
  | succ k ih =>
    rw [pow_succ'] at hu
    obtain ⟨a,ha,b,hb,rfl⟩ := Language.mem_mul.mp hu
    rw [h.fixed_inside hi.left ha,ih (hi.right (h.sub ha)) hb,
      Nat.add_comm k,wordPower_add,wordPower_one]

private theorem star_bound (h : Control B S R X x N) (hx : x ∈ S)
    (J : Window B S R) : J.Bounded X∗ ((1+3*N)*J.unit) := by
  have hb := h.bound J
  have hm : ∀ p u, J.Inside p u → u ∈ X∗ → u.length ≤ J.unit + N*J.unit := by
    intro p u hi hu
    rw [Language.kstar_eq_iSup_pow,Language.mem_iSup] at hu
    obtain ⟨k,hk⟩ := hu
    cases k with
    | zero =>
      rw [pow_zero] at hk
      rw [(Language.mem_one _).mp hk]
      exact Nat.zero_le _
    | succ k =>
      have he := h.run_inside hi hk
      rw [pow_succ'] at hk
      obtain ⟨a,ha,b,_,rfl⟩ := Language.mem_mul.mp hk
      have hl := hb.length hi.left ha
      rw [h.fixed_inside hi.left ha] at hl
      rw [he] at hi ⊢
      exact le_trans (J.ban _ _ _ hi.1 hx hi.2.1 hi.2.2.1 hi.2.2.2).2.le (Nat.add_le_add_left hl _)
  exact (hb.star h.sub hm).mono le_rfl (by ring_nf; exact le_rfl)

/-- Merge copies of the distinguished word and stop at the next other word. -/
theorem group (h : Control B S R X x N) (hx : x ∈ S) (k : ℕ) :
    Control B S R (if k < R then X ^ k else X ^ R * X∗)
      (wordPower x k) (1+3*N) := by
  have hle : (if k < R then X ^ k else X ^ R * X∗) ≤ X∗ := by
    split
    · exact pow_le_kstar
    · exact (mul_le_mul' pow_le_kstar le_rfl).trans_eq (kstar_mul_kstar X)
  refine ⟨hle.trans ((kstar_mono h.sub).trans_eq (kstar_idem _)),?_,
    fun J => (h.star_bound hx J).mono hle le_rfl⟩
  have all (r : ℕ) : Control B S R (X ^ r) (wordPower x r) (r*N) := by
    induction r with
    | zero => simpa using (one (B := B) (S := S) (R := R))
    | succ i ih =>
      rw [pow_succ,wordPower_add,wordPower_one,Nat.succ_mul]
      exact ih.mul h
  split
  · exact (all k).choice
  · right
    rintro _ ⟨a,ha,b,_,rfl⟩
    rcases (all R).choice with hf|hv
    · rw [hf _ ha]
      exact ⟨[],Language.nil_mem_kstar _,x,hx,prefix_append _ _⟩
    · obtain ⟨p,hp,z,hz,hw⟩ := hv a ha
      exact ⟨p,hp,z,hz,hw.trans (prefix_append _ _)⟩

theorem var_star (h : Control B S R X x N) (hv : ∀ u ∈ X, Witness B S R u)
    (J : Window B S R) : J.Bounded X∗ (N*J.unit+0+N*J.unit) := by
  apply (h.bound J).star h.sub
  rintro p u hi ⟨l,rfl,hl⟩
  cases l with
  | nil => exact le_rfl
  | cons a l =>
    obtain ⟨q,hq,z,hz,t,rfl⟩ := hv a (hl a (by simp))
    rw [flatten_cons] at hi
    have hh := hi.left.left.right hq
    exact ((J.ban _ _ _ hh.1 hz hh.2.1 hh.2.2.1 hh.2.2.2).1 rfl).elim

end Control
end StarHeight.Sync
