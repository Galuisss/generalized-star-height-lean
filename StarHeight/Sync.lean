module

public import StarHeight.LayerBound

/-! Synchronization under repeated grouping (Lemma 14.4).
Test purity on finite powers. Each period must end at a boundary of the
first code, so it can be read as a word of labels one level higher. -/

@[expose] public section
open scoped Computability
open List OAI.GeneralizedStarHeight PeriodicTemplates EpisodeAlgebra
namespace StarHeight.CountTower

universe u
variable {α A D : Type u} {B : Language α} {R b L : ℕ}

private theorem first_domain (hB : IsPrefixCode B) (z : Codeword B) :
    (⨆ a, (First R hB z).labelLanguage a)∗ = 1 + B∗ * (B - {z.val}) := by
  have he : B - (B - {z.val}) = {z.val} := by
    apply Language.ext
    intro x
    change (x ∈ B ∧ ¬(x ∈ B ∧ x ≠ z.val)) ↔ x = z.val
    exact ⟨fun h => by_contra fun hne => h.2 ⟨h.1,hne⟩,by rintro rfl; simp [z.property]⟩
  have hs : B - {z.val} ≤ B := fun _ h => h.1
  rw [← returns_star hs,he]
  congr 1
  apply Language.ext
  intro w
  rw [Language.mem_iSup,Language.mem_mul]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨k,_,hw⟩ := (expands_step (T := letters) hB z a w).mp ha
    rw [expands_letters] at hw
    exact ⟨_,(singleton_star _ _).mpr ⟨k,rfl⟩,a.2.val.val,
      ⟨a.2.val.property,fun h => a.2.property (Subtype.ext h)⟩,(show w = _ from hw).symm⟩
  · rintro ⟨q,hq,x,⟨hb,hne⟩,rfl⟩
    obtain ⟨k,rfl⟩ := (singleton_star _ _).mp hq
    let a : Codeword B := ⟨x,hb⟩
    have hn : a ≠ z := fun h => hne (congrArg Subtype.val h)
    refine ⟨(⟨min k R,Nat.lt_succ_of_le (min_le_right _ _)⟩,⟨a,hn⟩),
      (expands_step (T := letters) hB z _ _).mpr ⟨k,rfl,?_⟩⟩
    rw [expands_letters]
    rfl

private theorem last_unique (hB : IsPrefixCode B) {u v c d : List α} (hu : u ∈ B∗)
    (hv : v ∈ B∗) (hc : c ∈ B) (hd : d ∈ B) (h : u ++ c = v ++ d) : c = d := by
  obtain ⟨as,rfl,ha⟩ := Language.mem_kstar.mp hu
  obtain ⟨bs,rfl,hb⟩ := Language.mem_kstar.mp hv
  have eq := flatten_injective hB.toOAI
    (AllIn.append ha (show AllIn B [c] by simpa [AllIn]))
    (AllIn.append hb (show AllIn B [d] by simpa [AllIn])) (by simpa)
  exact List.singleton_injective (List.append_inj_right' eq rfl)

theorem first_root (hB : IsPrefixCode B) (z : Codeword B) (x : List α) (k : ℕ) (hk : 0 < k)
    (hx : x ∈ B∗) (hw : wordPower x k ∈ (⨆ a, (First R hB z).labelLanguage a)∗) :
    x ∈ (⨆ a, (First R hB z).labelLanguage a)∗ := by
  rw [first_domain] at hw ⊢
  have hlast := hx
  rw [← Language.one_add_kstar_mul_self_eq_kstar B] at hlast
  rcases hlast with hnil | ⟨a,ha,b,hb,e⟩
  · exact Or.inl hnil
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.succ_eq_add_one,wordPower_add,wordPower_one,← e,← append_assoc] at hw
  rcases hw with hnil|⟨v,hv,d,⟨hd,hne⟩,hd'⟩
  · exact (hB.nonempty ((List.append_eq_nil_iff.mp hnil).2 ▸ hb)).elim
  have hp : wordPower x n ∈ B∗ := by
    clear hk hd'
    induction n with
    | zero => exact Language.nil_mem_kstar _
    | succ i ih =>
      rw [wordPower_add,wordPower_one]
      exact mem_star_append ih hx
  rw [e] at hd'
  have he := last_unique hB hv (mem_star_append hp ha) hd hb hd'
  exact Or.inr ⟨a,ha,b,⟨hb,he ▸ hne⟩,e⟩

private theorem labels_unique (T : CountTower α R A) {s t : List A} {x : List α}
    (hs : x ∈ T.expands s) (ht : x ∈ T.expands t) : s = t :=
  (T.labelLanguage_isLabelCode.wordLanguage_prefix hs ht prefix_rfl).1.eq_of_length_le
    (T.labelLanguage_isLabelCode.wordLanguage_prefix ht hs prefix_rfl).1.length_le

private theorem raise_root {U : CountTower α R D} {V : CountTower D R A}
    {T : CountTower α R A} (h : Layers U V T) {w : List A}
    (hp : PureCode (V.expands w)) (x : List α) (k : ℕ) (hk : 0 < k)
    (hx : x ∈ (⨆ a, U.labelLanguage a)∗) (hw : wordPower x k ∈ (T.expands w)∗) :
    x ∈ (T.expands w)∗ := by
  obtain ⟨u,hu⟩ := (wordLanguage_mem_iSup_star U.labelLanguage x).mp hx
  obtain ⟨v,hv,he⟩ := (h.star w _).mp hw
  have hv' : v = wordPower u k := by
    apply labels_unique U he
    rw [expands_power]
    exact Language.mem_pow.mpr ⟨replicate k x,wordPower_replicate _ _,
      length_replicate,fun a ha => (mem_replicate.mp ha).2.symm ▸ hu⟩
  exact (h.star w _).mpr ⟨u,hp u k hk (hv' ▸ hv),hu⟩

theorem pure {α A : Type u} {T : CountTower α R A} (hv : T.Valid b) (hR : 2 ≤ R)
    (w : List A) (hw : IsPrimitiveWord (T.wordRep w))
    (hn : 2 * T.overlapBound b * w.length < R) : PureCode (T.expands w) := by
  by_cases ht : 0 < T.depth
  · obtain ⟨B,hB,z,V,h⟩ := peel T ht
    have hp : PureCode (V.expands w) := pure (T := V) (h.valid hv) hR w
      ((First R hB z).primitive_of_wordRep (by rwa [← h.rep]))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h.bound)) hn)
    intro x k hk hx
    have hb := root_bottom h hv hw hR hn x k hk hx
    obtain ⟨v,_,he⟩ := (h.star w _).mp hx
    have hdom := (wordLanguage_mem_iSup_star _ _).mpr ⟨v,he⟩
    exact raise_root h hp x k hk (first_root hB z x k hk hb hdom) hx
  · cases T with
    | step => simp [depth] at ht
    | letters =>
      rw [expands_letters]
      rw [rep_letters] at hw
      intro x k hk hx
      obtain ⟨n,hn⟩ := (singleton_star _ _).mp hx
      by_cases he : x = []
      · exact he.symm ▸ Language.nil_mem_kstar _
      exact (singleton_star _ _).mpr (Sync.star_root he hw hn hk)
termination_by T.depth
decreasing_by exact h.depth (by simp [First,depth])

theorem starsAtMost [Finite α] {T : CountTower α R A} (hv : T.Valid b)
    (hR : 2 ≤ R) (h : 2 * T.overlapBound b * max L b < R) : T.StarsAtMost L := by
  induction T generalizing L with
  | letters => exact letters_starsAtMost _
  | @step A T B hB z ih =>
    have hb : 0 < b := lt_of_lt_of_le
      (length_pos_of_ne_nil fun e => hB.nonempty (e ▸ z.property)) (hv.2.2.1 _ z.property)
    have hs : T.overlapBound b ≤ (T.step B hB z).overlapBound b := by
      rw [overlapBound]
      exact le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (show 0 < 4 by decide) hb)) (by omega)
    have ht := ih hv.1 (L := b) (lt_of_le_of_lt (Nat.mul_le_mul
      (Nat.mul_le_mul_left 2 hs) (by simp)) h)
    have hf := labelLanguage_step_height hB z ht (hv.2.2.1 _ z.property) hv.2.2.2.1
    refine ⟨hf,?_⟩
    intro w hw hprim
    apply (pure hv hR w hprim (lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (hw.trans (le_max_left _ _))) h)).starFree
    · have hcode := (T.step B hB z).labelLanguage_isLabelCode
      constructor
      · intro he
        apply hprim.1
        rw [hcode.wordLanguage_empty he]
        rfl
      · exact fun hu hv hpre => (hcode.wordLanguage_prefix hu hv hpre).2 rfl
    · exact atMost_wordLanguage hf _

end StarHeight.CountTower
