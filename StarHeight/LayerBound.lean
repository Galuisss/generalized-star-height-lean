module

public import StarHeight.Peel

/-! The overlap bound propagated through all grouping levels. -/

@[expose] public section
open scoped Computability
open List OAI.GeneralizedStarHeight.PeriodicTemplates
namespace StarHeight.CountTower
open Sync

universe u
variable {α A D : Type u} {R b n : ℕ} {S : Set (List α)} {B : Language α}
  {C : Language A} {T : CountTower α R A}

def First {α : Type u} (R : ℕ) {B : Language α} (hB : IsPrefixCode B) (z : Codeword B) :=
  (letters : CountTower α R α).step B hB z

theorem peel (T : CountTower α R A) (h : 0 < T.depth) :
    ∃ (B : Language α) (hB : IsPrefixCode B) (z : Codeword B)
      (V : CountTower (Fin (R+1) × {a : Codeword B // a ≠ z}) R A),
      Layers (First R hB z) V T := by
  induction T with
  | letters => contradiction
  | @step A T B hB z ih =>
    by_cases ht : 0 < T.depth
    · obtain ⟨F,hF,f,V,hV⟩ := ih ht
      exact ⟨F,hF,f,_,.step hB z hV⟩
    · cases T with
      | letters => exact ⟨B,hB,z,_,.base⟩
      | step => simp [depth] at ht

theorem control_word (h : ∀ a, Control B S R (T.labelLanguage a) (T.labelRep a) n)
    (w : List A) : Control B S R (T.expands w) (T.wordRep w) (w.length * n) := by
  induction w with
  | nil => rw [length_nil,zero_mul];exact .one
  | cons a w ih =>
    rw [length_cons,Nat.succ_mul,Nat.add_comm]
    exact (h a).mul ih

private theorem control_group (hC : IsPrefixCode C) (z : Codeword C)
    (hz : T.wordRep z.val ∈ S)
    (h : ∀ a : Codeword C, Control B S R (T.expands a.val) (T.wordRep a.val) n)
    (a : Fin (R+1) × {a : Codeword C // a ≠ z}) :
    Control B S R ((T.step C hC z).labelLanguage a) ((T.step C hC z).labelRep a) (1+4*n) := by
  rw [rep_step,wordRep_append,wordRep_power]
  have h₀ := ((h z).group hz a.1.val).mul (h a.2.val)
  rw [show 1 + 3*n + n = 1 + 4*n by omega] at h₀
  obtain ⟨i,a⟩ := a
  by_cases hi : i.val < R
  · rw [ite_eq_left hi] at h₀
    simpa only [labelLanguage,ite_eq_left hi,expands] using h₀
  · rw [ite_eq_right hi] at h₀
    simpa only [labelLanguage,ite_eq_right hi,expands] using h₀

private def Bounds (T : CountTower α R A) (B : Language α) (S : Set (List α)) (b : ℕ) : Prop :=
  (∀ z ∈ T.skippedReps, z ∈ B∗) ∧
  ∀ a, Control B S R (T.labelLanguage a) (T.labelRep a) (T.overlapBound b)

private theorem first_bound (hB : IsPrefixCode B) (z : Codeword B)
    (hv : (First R hB z).Valid b) (hs : ∀ w ∈ (First R hB z).skippedReps, w ∈ S) :
    Bounds (First R hB z) B S b := by
  have hh := hv.2.2.1
  constructor
  · intro w hw
    simp only [First,skippedReps,rep_letters,mem_singleton] at hw
    exact hw.symm ▸ mem_star_single z.property
  · intro a
    have h : ∀ x : Codeword B, Control B S R
        ((letters : CountTower α R α).expands x.val)
        ((letters : CountTower α R α).wordRep x.val) b := by
      intro x
      rw [expands_letters,rep_letters]
      exact .atom x.property (hh _ x.property)
    have hg := control_group hB z (hs _ (mem_cons_self ..)) h a
    simpa only [First,overlapBound,Nat.mul_one] using hg

private theorem bounds_step (hC : IsPrefixCode C) (z : Codeword C)
    (hv : (T.step C hC z).Valid b) (hs : T.wordRep z.val ∈ S) (ht : Bounds T B S b) :
    Bounds (T.step C hC z) B S b := by
  have h (a : Codeword C) : Control B S R (T.expands a.val) (T.wordRep a.val)
      (b * T.overlapBound b) := (control_word ht.2 a.val).mono
        (Nat.mul_le_mul_right _ (hv.2.2.1 _ a.property))
  constructor
  · intro u hu
    rw [skippedReps] at hu
    rcases mem_cons.mp hu with rfl|hu
    · exact (h z).sub (T.wordRep_mem _)
    · exact ht.1 _ hu
  · intro a
    simpa only [overlapBound,Nat.mul_assoc] using control_group hC z hs h a

private theorem Layers.bounds {U : CountTower α R D} {V : CountTower D R A}
    (h : Layers U V T) (hu : U.Valid b → (∀ z ∈ U.skippedReps, z ∈ S) → Bounds U B S b)
    (hv : T.Valid b) (hs : ∀ z ∈ T.skippedReps, z ∈ S) : Bounds T B S b := by
  induction h with
  | base => exact hu hv hs
  | step hC z _ ih =>
    exact bounds_step hC z hv (hs _ (mem_cons_self ..))
      (ih hv.1 (fun z hz => hs z (mem_cons_of_mem _ hz)))

theorem valid_primitive (h : T.Valid b) : ∀ z ∈ T.skippedReps, IsPrimitiveWord z := by
  induction T with
  | letters => simp [skippedReps]
  | step _ _ _ z ih =>
    intro w hw
    rw [skippedReps] at hw
    rcases mem_cons.mp hw with rfl|hw
    · exact h.2.2.2.1
    · exact ih h.1 _ hw

theorem valid_unique (h : T.Valid b) :
    ∀ z ∈ T.skippedReps, ∀ y ∈ T.skippedReps, z.IsRotated y → z = y := by
  induction T with
  | letters => simp [skippedReps]
  | step _ _ _ z ih =>
    intro x hx y hy e
    simp only [skippedReps,mem_cons] at hx hy
    rcases hx with rfl|hx <;> rcases hy with rfl|hy
    · rfl
    · exact (h.2.2.2.2 _ hy e).elim
    · exact (h.2.2.2.2 _ hx e.symm).elim
    · exact ih h.1 _ hx _ hy e

theorem root_bottom {hB : IsPrefixCode B} {z : Codeword B}
    {V : CountTower (Fin (R+1) × {a : Codeword B // a ≠ z}) R A}
    (h : Layers (First R hB z) V T) (hv : T.Valid b)
    {w : List A} (hw : IsPrimitiveWord (T.wordRep w)) (hr : 2 ≤ R)
    (hn : 2 * T.overlapBound b * w.length < R)
    (x : List α) (k : ℕ) (hk : 0 < k) (hx : wordPower x k ∈ (T.expands w)∗) :
    x ∈ B∗ := by
  let S : Set (List α) := {u | u ∈ T.skippedReps}
  have hb := h.bounds (S := S) (first_bound hB z) hv (fun _ ha => ha)
  have hroot : Roots S B := ⟨valid_primitive hv,hb.1,valid_unique hv⟩
  exact (control_word hb.2 w).root_mem hB hroot hw (T.wordRep_mem _) hr
    (by rwa [Nat.mul_comm w.length,← Nat.mul_assoc]) hk hx

end StarHeight.CountTower
