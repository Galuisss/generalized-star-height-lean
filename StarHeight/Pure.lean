module

public import StarHeight.Stability
public import OAI.Computability.StarHeight.PeriodicSplicing

/-! Schützenberger's pure-code criterion in finite-word form. -/

@[expose] public section
open scoped Computability
open OAI.GeneralizedStarHeight PeriodicTemplates EpisodeAlgebra
namespace StarHeight
variable {α : Type*} {C : Language α}

def PureCode (C : Language α) : Prop :=
  ∀ (x : List α) (k : ℕ), 0 < k → wordPower x k ∈ C∗ → x ∈ C∗

namespace IsPrefixCode
variable (hc : IsPrefixCode C)
include hc

theorem cancel_star {u v : List α} (hu : u ∈ C∗) (hw : u ++ v ∈ C∗) : v ∈ C∗ := by
  obtain ⟨es,rfl,hes⟩ := Language.mem_kstar.mp hu
  obtain ⟨fs,he,hfs⟩ := Language.mem_kstar.mp hw
  obtain ⟨gs,rfl⟩ := flatten_prefix hc.toOAI hes hfs ⟨v,he⟩
  rw [List.flatten_append] at he
  exact Language.mem_kstar.mpr ⟨gs,List.append_cancel_left he,AllIn.of_append_right hfs⟩

theorem reset {u : List α} (hu : u ∈ C∗) (v : List α) :
    C∗.leftQuotient (u ++ v) = C∗.leftQuotient v := by
  apply Language.ext
  intro y
  rw [Language.mem_leftQuotient, Language.mem_leftQuotient,List.append_assoc]
  exact ⟨hc.cancel_star hu,mem_star_append hu⟩

private theorem hit (hp : PureCode C) (a x b c : List α) (hx : x = b ++ c)
    (m n : ℕ) (hmn : m < n) (hm : a ++ wordPower x m ++ b ∈ C∗)
    (hn : a ++ wordPower x n ++ b ∈ C∗) :
    C∗.leftQuotient (a ++ wordPower x (m+1)) =
    C∗.leftQuotient (a ++ wordPower x (m+1+1)) := by
  have rotation (i : ℕ) : wordPower x i ++ b = b ++ wordPower (c ++ b) i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [wordPower_add,wordPower_one,hx,List.append_assoc,List.append_assoc,
        ← List.append_assoc (wordPower (b ++ c) i) b,← hx,ih]
      simp [wordPower_add]
  obtain ⟨k,hk,hk'⟩ : ∃ k : ℕ, 0 < k ∧ n = m + k := ⟨n-m,by omega,by omega⟩
  have hstep : c ++ b ∈ C∗ := by
    apply hp _ _ hk
    apply hc.cancel_star hm
    rw [hk',wordPower_add,List.append_assoc,List.append_assoc,rotation] at hn
    simpa only [List.append_assoc] using hn
  have hnext : a ++ wordPower x (m+1) ++ b ∈ C∗ := by
    simpa [wordPower_add,hx] using mem_star_append hm hstep
  have resetAt (i : ℕ) (hh : a ++ wordPower x i ++ b ∈ C∗) :
      C∗.leftQuotient (a ++ wordPower x (i+1)) = C∗.leftQuotient c := by
    simpa [wordPower_add,hx] using hc.reset hh c
  exact (resetAt m hm).trans (resetAt (m+1) hnext).symm

end IsPrefixCode

private theorem no_reset {r : List α} (hr : r ∈ remainder C) (hne : r ≠ []) :
    C∗.leftQuotient r = C.leftQuotient r * C∗ := by
  apply Language.ext
  intro w
  rw [Language.mem_leftQuotient,Language.mem_mul]
  constructor
  · rintro ⟨es,he,hes⟩
    cases es with
    | nil => exact (hne (List.append_eq_nil_iff.mp he).1).elim
    | cons u es =>
      rw [List.flatten_cons] at he
      have hu := hes u (by simp)
      rcases List.append_eq_append_iff.mp he with ⟨x,rfl,hx⟩|⟨x,hx,_⟩
      · exact ⟨x,hu,_,Language.join_mem_kstar (L := es)
          (fun e h => hes e (List.mem_cons_of_mem _ h)),hx.symm⟩
      · exact (hr u hu ⟨x,hx.symm⟩).elim
  · rintro ⟨x,hx,y,hy,rfl⟩
    rw [← List.append_assoc]
    exact mem_star_append (mem_star_single hx) hy

theorem prefix_repeat {u x : List α} {k : ℕ} (h : u <+: wordPower x k) :
    ∃ i b, b <+: x ∧ u = wordPower x i ++ b := by
  induction k with
  | zero =>
    obtain ⟨v,hv⟩ := h
    exact ⟨0,[],List.nil_prefix,(List.append_eq_nil_iff.mp hv).1⟩
  | succ k ih =>
    rw [wordPower_add,wordPower_one] at h
    rcases List.prefix_or_prefix_of_prefix h (List.prefix_append _ _) with h' | ⟨b,hb⟩
    · exact ih h'
    · subst u
      exact ⟨k,b,(List.prefix_append_right_inj _).mp h,rfl⟩

private theorem after_last {a x : List α} (hc : IsPrefixCode C) (hs : Stable C)
    (M : ℕ) (hM : ∀ i ≥ M, ∀ b, b <+: x → a ++ wordPower x i ++ b ∉ C∗) :
    ∃ i : ℕ, C∗.leftQuotient (a ++ wordPower x i) =
      C∗.leftQuotient (a ++ wordPower x (i+1)) := by
  obtain ⟨es,r,he,hr,hw⟩ := factor_remainder hc.nonempty (a ++ wordPower x M)
  have hstar := Language.join_mem_kstar he
  have hne : r ≠ [] := by
    rintro rfl
    exact hM M le_rfl [] List.nil_prefix (by simpa [hw] using hstar)
  have hn (k : ℕ) : r ++ wordPower x k ∈ remainder C := by
    rintro e he' h
    rcases List.prefix_or_prefix_of_prefix h (List.prefix_append r _) with he | ⟨u,hu⟩
    · exact hr e he' he
    · subst e
      obtain ⟨i,b,hb,rfl⟩ := prefix_repeat ((List.prefix_append_right_inj _).mp h)
      exact hM (M+i) (by omega) b hb (by
        rw [wordPower_add,← List.append_assoc,hw]
        simpa only [List.append_assoc] using mem_star_append hstar (mem_star_single he'))
  have eq (k : ℕ) : C∗.leftQuotient (a ++ wordPower x (M+k)) =
      C.leftQuotient (r ++ wordPower x k) * C∗ := by
    rw [wordPower_add,← List.append_assoc,hw,List.append_assoc,hc.reset hstar,no_reset (hn k)]
    exact fun h => hne (List.append_eq_nil_iff.mp h).1
  obtain ⟨n,h⟩ := hs x
  refine ⟨M+n,?_⟩
  rw [Nat.add_assoc,eq,eq]
  exact congrArg (· * C∗) (Language.ext (fun b => h r b))

/-- For a star-free prefix code the purity test suffices for star-freeness of its star. -/
theorem PureCode.starFree [Finite α] (hp : PureCode C) (hc : IsPrefixCode C)
    (hs : AtMost 0 C) : AtMost 0 C∗ := by
  classical
  apply starFree_of_quotients (regular_kstar hs.regular)
  intro a x
  let hits (b : List α) : Set ℕ := {n | a ++ wordPower x n ++ b ∈ C∗}
  by_cases h : ∀ b ∈ x.inits, (hits b).Finite
  · obtain ⟨m,hm⟩ := (x.inits.finite_toSet.biUnion h).exists_le
    apply after_last hc (Stable.of_starFree hs) (m+1)
    intro i hi b hb hh
    exact (Nat.not_le.mpr hi) (hm i (Set.mem_iUnion.mpr
      ⟨b,Set.mem_iUnion.mpr ⟨(List.mem_inits _ _).mpr hb,hh⟩⟩))
  · push Not at h
    obtain ⟨b,hb,hb'⟩ := h
    obtain ⟨c,hc'⟩ := (List.mem_inits _ _).mp hb
    obtain ⟨m,hm⟩ := Set.Infinite.nonempty hb'
    obtain ⟨n,hn,hne⟩ := Set.Infinite.exists_notMem_finite hb' (Set.finite_Iic m)
    exact ⟨m+1,hc.hit hp a x b c hc'.symm m n (lt_of_not_ge hne) hm hn⟩

end StarHeight
