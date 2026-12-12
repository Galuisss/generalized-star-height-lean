module

public import StarHeight.Alignment
public import StarHeight.CountsLabels

/-! Expand a tower in two stages. -/

@[expose] public section

open scoped Computability
open List OAI.GeneralizedStarHeight.PeriodicTemplates
namespace StarHeight.CountTower
universe u
variable {α A D F : Type u} {R b : ℕ}

theorem wordRep_power (T : CountTower α R A) (w : List A) (n : ℕ) :
    T.wordRep (wordPower w n) = wordPower (T.wordRep w) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wordPower_add,wordPower_one,wordRep_append,ih,wordPower_add,wordPower_one]

theorem wordRep_rotated (T : CountTower α R A) {x y : List A} (h : x.IsRotated y) :
    (T.wordRep x).IsRotated (T.wordRep y) := by
  obtain ⟨n,hn,rfl⟩ := isRotated_iff_mod.mp h
  rw [rotate_eq_drop_append_take hn,wordRep_append]
  conv_lhs => rw [← take_append_drop n x,wordRep_append]
  exact isRotated_append

theorem primitive_of_wordRep (T : CountTower α R A) {w : List A}
    (h : IsPrimitiveWord (T.wordRep w)) : IsPrimitiveWord w := by
  rw [isPrimitiveWord_iff_wordPower] at h ⊢
  refine ⟨fun he => h.1 (by rw [he];rfl),?_⟩
  rintro v k hk rfl
  exact h.2 _ _ hk (wordRep_power T v k)

theorem rep_letters (w : List α) : (letters : CountTower α R α).wordRep w = w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (List.cons a) ih

theorem expands_letters (w : List α) : (letters : CountTower α R α).expands w = {w} :=
  letter_wordLanguage _

theorem expands_append (T : CountTower α R A) (x y : List A) :
    T.expands (x ++ y) = T.expands x * T.expands y :=
  wordLanguage_append _ _ _

theorem expands_power (T : CountTower α R A) (x : List A) (k : ℕ) :
    T.expands (wordPower x k) = T.expands x ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wordPower_add,wordPower_one,expands_append,ih,pow_succ]

theorem expands_step {T : CountTower α R A} {B : Language A}
    (hB : IsPrefixCode B) (z : Codeword B)
    (p : Fin (R+1) × {b : Codeword B // b ≠ z}) (w : List α) :
    w ∈ (T.step B hB z).labelLanguage p ↔ ∃ k, min k R = p.1.val ∧
      w ∈ T.expands (wordPower z.val k ++ p.2.val.val) := by
  rw [labelLanguage_step_iff hB z]
  simp only [wordLanguage_append,wordLanguage_replicate,wordLanguage_cons,wordLanguage_nil,
    mul_one,expands_append,expands_power]

theorem rep_step (T : CountTower α R A) {B : Language A}
    (hB : IsPrefixCode B) (z : Codeword B)
    (p : Fin (R+1) × {b : Codeword B // b ≠ z}) :
    (T.step B hB z).labelRep p =
      T.wordRep (wordPower z.val p.1.val ++ p.2.val.val) := by
  simp only [labelRep,wordPower_replicate,flatten_append,flatten_cons,flatten_nil,append_nil]
  rfl

/-- U is the bottom layer, V is the remaining tower over U's labels. -/
inductive Layers (U : CountTower α R D) :
    {A : Type u} → CountTower D R A → CountTower α R A → Prop
  | base : Layers U .letters U
  | step {A : Type u} {V : CountTower D R A} {T : CountTower α R A} {B : Language A}
      (hB : IsPrefixCode B) (z : Codeword B) (h : Layers U V T) :
      Layers U (V.step B hB z) (T.step B hB z)

namespace Layers
variable {U : CountTower α R D} {V : CountTower D R A} {T : CountTower α R A}

theorem rep (h : Layers U V T) (w : List A) : T.wordRep w = U.wordRep (V.wordRep w) := by
  induction h with
  | base => rw [rep_letters]
  | @step A V T B hB z _ ih =>
    induction w with
    | nil => rfl
    | cons p w hw =>
      change (T.step B hB z).labelRep p ++ (T.step B hB z).wordRep w =
        U.wordRep ((V.step B hB z).labelRep p ++ (V.step B hB z).wordRep w)
      rw [wordRep_append,hw,rep_step,rep_step,ih]

theorem expands (h : Layers U V T) (w : List A) (x : List α) :
    x ∈ T.expands w ↔ ∃ v, v ∈ V.expands w ∧ x ∈ U.expands v := by
  induction h generalizing x with
  | base =>
    rw [expands_letters]
    exact ⟨fun hx => ⟨_,rfl,hx⟩,fun ⟨_,(rfl : _ = w),hx⟩ => hx⟩
  | @step A V T B hB z h ih =>
    induction w generalizing x with
    | nil =>
      refine ⟨fun h => ⟨[],rfl,h⟩,?_⟩
      rintro ⟨v,(rfl : v = []),hx⟩
      exact hx
    | cons p w hw =>
      change x ∈ (T.step B hB z).labelLanguage p * (T.step B hB z).expands w ↔
        ∃ v, v ∈ (V.step B hB z).labelLanguage p * (V.step B hB z).expands w ∧ x ∈ U.expands v
      constructor
      · rintro ⟨a,ha,b,hb,rfl⟩
        obtain ⟨k,hk,ha⟩ := (expands_step hB z p a).mp ha
        obtain ⟨s,hs,hs'⟩ := (ih _ _).mp ha
        obtain ⟨t,ht,ht'⟩ := (hw _).mp hb
        exact ⟨s ++ t,Language.append_mem_mul ((expands_step hB z p s).mpr ⟨k,hk,hs⟩) ht,
          by rw [expands_append];exact Language.append_mem_mul hs' ht'⟩
      · rintro ⟨_,⟨s,hs,t,ht,rfl⟩,hx⟩
        obtain ⟨k,hk,hs⟩ := (expands_step hB z p s).mp hs
        rw [expands_append] at hx
        obtain ⟨a,ha,b,hb,rfl⟩ := Language.mem_mul.mp hx
        exact Language.append_mem_mul ((expands_step hB z p a).mpr
          ⟨k,hk,(ih _ _).mpr ⟨s,hs,ha⟩⟩) ((hw _).mpr ⟨t,ht,hb⟩)

theorem skipped (h : Layers U V T) (w : List D) (hw : w ∈ V.skippedReps) :
    U.wordRep w ∈ T.skippedReps := by
  induction h with
  | base => contradiction
  | step _ z h ih =>
    rw [skippedReps] at hw ⊢
    rcases mem_cons.mp hw with rfl|hw
    · exact mem_cons.mpr (.inl (h.rep _).symm)
    · exact mem_cons_of_mem _ (ih hw)

theorem valid (h : Layers U V T) (ht : T.Valid b) : V.Valid b := by
  induction h with
  | base => trivial
  | step hB z h ih =>
    obtain ⟨ht,hf,hl,hz,hu⟩ := ht
    rw [h.rep] at hz hu
    exact ⟨ih ht,hf,hl,U.primitive_of_wordRep hz,
      fun w hw he => hu _ (h.skipped w hw) (U.wordRep_rotated he)⟩

theorem bound (h : Layers U V T) : V.overlapBound b ≤ T.overlapBound b := by
  induction h with
  | base =>
    cases U <;> simp [overlapBound]
  | step _ _ _ ih =>
    rw [overlapBound,overlapBound]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _

theorem depth (h : Layers U V T) (hu : 0 < U.depth) : V.depth < T.depth := by
  induction h with
  | base => exact hu
  | step _ _ _ ih => exact Nat.succ_lt_succ ih

theorem star (h : Layers U V T) (w : List A) (x : List α) :
    x ∈ (T.expands w)∗ ↔ ∃ y, y ∈ (V.expands w)∗ ∧ x ∈ U.expands y := by
  simp only [Language.kstar_eq_iSup_pow, Language.mem_iSup, ← expands_power, h.expands]
  exact ⟨fun ⟨k,y,hy,hx⟩ => ⟨y,⟨k,hy⟩,hx⟩,fun ⟨y,⟨k,hy⟩,hx⟩ => ⟨k,y,hy,hx⟩⟩

end Layers
end StarHeight.CountTower
