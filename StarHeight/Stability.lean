module

public import StarHeight.Aperiodic
public import StarHeight.Regular

/-! Two-sided stabilization and its finite-quotient version. -/

@[expose] public section
open OAI.GeneralizedStarHeight PeriodicTemplates
open scoped Computability
namespace StarHeight
variable {α : Type*} {L R : Language α}

/-- Contexts may be arbitrary. The threshold depends only on the repeated word. -/
def Stable (L : Language α) : Prop :=
  ∀ x : List α, ∃ n : ℕ, ∀ a b, a ++ wordPower x n ++ b ∈ L ↔
    a ++ wordPower x (n + 1) ++ b ∈ L

namespace Stable

theorem eventual (h : Stable L) (x : List α) : ∃ n : ℕ, ∀ m ≥ n, ∀ a b,
    a ++ wordPower x m ++ b ∈ L ↔ a ++ wordPower x (m+1) ++ b ∈ L := by
  obtain ⟨n,hn⟩ := h x
  refine ⟨n,?_⟩
  rintro m hm a b
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa only [Nat.add_assoc,wordPower_add,List.append_assoc] using hn (a ++ wordPower x k) b

theorem add (hl : Stable L) (hr : Stable R) : Stable (L+R) := by
  intro x
  obtain ⟨i,hi⟩ := hl.eventual x
  obtain ⟨j,hj⟩ := hr.eventual x
  exact ⟨max i j,fun a b => or_congr (hi _ (le_max_left _ _) a b) (hj _ (le_max_right _ _) a b)⟩

private theorem splice {x : List α} {i j i' j' : ℕ}
    (he : i+j' = i'+j)
    (hl : ∀ a b, a ++ wordPower x i ++ b ∈ L → a ++ wordPower x i' ++ b ∈ L)
    (hr : ∀ a b, a ++ wordPower x j ++ b ∈ R → a ++ wordPower x j' ++ b ∈ R)
    (a b : List α) (h : a ++ wordPower x (i+j) ++ b ∈ L*R) :
    a ++ wordPower x (i'+j) ++ b ∈ L*R := by
  rw [wordPower_add,← List.append_assoc,List.append_assoc _ (wordPower x j)] at h
  obtain ⟨c,hc,d,hd,hw⟩ := Language.mem_mul.mp h
  rcases List.append_eq_append_iff.mp hw with ⟨e,hc',hd'⟩|⟨e,hc',hd'⟩
  · have h' : e ++ wordPower x j ++ b ∈ R := by rwa [List.append_assoc,← hd']
    rw [← he,wordPower_add,← List.append_assoc,hc']
    exact Language.mem_mul.mpr ⟨c,hc,_,hr _ _ h',by simp⟩
  · rw [hc'] at hc
    rw [wordPower_add,← List.append_assoc]
    exact Language.mem_mul.mpr ⟨_,hl _ _ hc,d,hd,by simp [hd']⟩

theorem mul (hl : Stable L) (hr : Stable R) : Stable (L*R) := by
  intro x
  obtain ⟨i,hi⟩ := hl.eventual x
  obtain ⟨j,hj⟩ := hr.eventual x
  refine ⟨(i+1)+j,fun a b => ?_⟩
  constructor
  · rw [show i+1+j+1 = (i+1+1)+j by omega]
    exact splice (i := i+1) (i' := i+1+1) (j := j) (j' := j+1) (by omega)
      (fun a b => (hi _ (by omega) a b).mp) (fun a b => (hj _ le_rfl a b).mp) a b
  · rw [show i+1+j+1 = (i+1)+(j+1) by omega,show i+1+j = i+(j+1) by omega]
    exact splice (i := i+1) (i' := i) (j := j+1) (j' := j) (by omega)
      (fun a b => (hi _ le_rfl a b).mpr) (fun a b => (hj _ le_rfl a b).mpr) a b

private theorem singleton (w : List α) : Stable ({w} : Language α) := by
  intro x
  by_cases hx : x = []
  · subst x
    exact ⟨0,by simp⟩
  have hlen (k : ℕ) : (wordPower x k).length = k * x.length := by
    induction k with
    | zero => simp
    | succ k ih => simp [wordPower_add,Nat.succ_mul,ih]
  refine ⟨w.length+1,fun a b => ?_⟩
  have ne (k : ℕ) (hk : w.length < k) : a ++ wordPower x k ++ b ≠ w := by
    intro e
    have h := congrArg List.length e
    rw [List.length_append,List.length_append,hlen] at h
    have := Nat.le_mul_of_pos_right k (List.length_pos_of_ne_nil hx)
    omega
  exact iff_of_false (ne _ (by omega)) (ne _ (by omega))

theorem of_starFree (h : AtMost 0 L) : Stable L := by
  obtain ⟨e,rfl,he⟩ := h
  induction e with
  | zero => exact fun _ => ⟨0,fun _ _ => Iff.rfl⟩
  | one => exact singleton []
  | letter a => exact singleton [a]
  | union _ _ ih ik => exact (ih (max_le_iff.mp he).1).add (ik (max_le_iff.mp he).2)
  | concat _ _ ih ik => exact (ih (max_le_iff.mp he).1).mul (ik (max_le_iff.mp he).2)
  | compl _ ih =>
    intro x
    obtain ⟨n,hn⟩ := ih he x
    exact ⟨n,fun a b => not_congr (hn a b)⟩
  | star e _ => simp [Expression.height] at he

end Stable

/-- A separate threshold for each reachable left quotient suffices. -/
theorem starFree_of_quotients [Finite α] (hreg : L.IsRegular)
    (h : ∀ a x : List α, ∃ n : ℕ, L.leftQuotient (a ++ wordPower x n) =
      L.leftQuotient (a ++ wordPower x (n+1))) : AtMost 0 L := by
  classical
  have : Finite (Set.range L.leftQuotient) := hreg.finite_range_leftQuotient.to_subtype
  suffices Aperiodic L.toDFA by
    simpa only [Language.accepts_toDFA] using this.starFree
  intro x
  let f := fun q => L.toDFA.evalFrom q x
  have evalQ (q : Set.range L.leftQuotient) (w : List α) :
      (L.toDFA.evalFrom q w).val = q.val.leftQuotient w := by
    induction w generalizing q with
    | nil => rfl
    | cons a w ih =>
      rw [DFA.evalFrom_cons,ih,Language.step_toDFA]
      exact (Language.leftQuotient_append _ [a] w).symm
  have ep (q : Set.range L.leftQuotient) (n : ℕ) :
      (f^[n] q).val = q.val.leftQuotient (wordPower x n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',wordPower_add,wordPower_one,
        Language.leftQuotient_append,← ih]
      exact evalQ _ _
  have ends (q : Set.range L.leftQuotient) : ∃ n, f^[n+1] q = f^[n] q := by
    obtain ⟨a,ha⟩ := q.property
    obtain ⟨n,hn⟩ := h a x
    refine ⟨n,Subtype.ext ?_⟩
    rw [ep,ep,← ha,← Language.leftQuotient_append,← Language.leftQuotient_append,hn]
  choose times ht using ends
  obtain ⟨N,hN⟩ := (Set.finite_range times).exists_le
  refine ⟨N,funext fun q => ?_⟩
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le' (hN (times q) ⟨q,rfl⟩)
  change f^[N+1] q = f^[N] q
  rw [hj,Nat.add_assoc,Function.iterate_add_apply,ht,Function.iterate_add_apply]

end StarHeight
