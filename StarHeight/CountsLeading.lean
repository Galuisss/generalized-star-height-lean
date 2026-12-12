module

public import StarHeight.CountsWildcard

/-! The leading-label step of the subsequence-count induction. -/

@[expose] public section

open List
open scoped Computability

namespace StarHeight

universe u
variable {A α : Type u}

abbrev CappedRun (z : A) (R : ℕ) := Fin (R + 1) × {a : A // a ≠ z}

def capRun (z : A) (R : ℕ) (r : LabelRun z) : CappedRun z R :=
  (⟨min r.1 R, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, r.2)

private theorem subsequenceCount_append_skip [DecidableEq A] (z : A) (v : List A)
    (hv : ∀ a ∈ v, a ≠ z) (w : List A) (r : ℕ) :
    subsequenceCount v (w ++ List.replicate r z) = subsequenceCount v w := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => simp [subsequenceCount]
    | cons b v =>
      suffices h : subsequenceCount (b :: v) (List.replicate r z ++ []) =
          subsequenceCount (b :: v) [] by simpa using h
      have hb := hv b (by simp)
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [List.replicate_succ, List.cons_append, subsequenceCount_cons, ite_eq_right hb,
          Nat.add_zero, ih]
  | cons a w ih =>
    cases v with
    | nil => simp [subsequenceCount]
    | cons b v =>
      rw [List.cons_append, subsequenceCount_cons, subsequenceCount_cons,
        ih _ hv, ih _ (fun a ha => hv a (List.mem_cons_of_mem _ ha))]

private theorem firstIndexCount_append_skip [DecidableEq A] (z b : A) (v : List A)
    (hv : ∀ a ∈ b :: v, a ≠ z) (w : List A) (r i : ℕ) :
    firstIndexCount (b :: v) (w ++ List.replicate r z) i =
      firstIndexCount (b :: v) w i := by
  induction w generalizing i with
  | nil =>
    have hb := hv b (by simp)
    induction r generalizing i with
    | zero => rfl
    | succ r ih =>
      rw [List.nil_append, List.replicate_succ, firstIndexCount_cons, ite_eq_right hb, add_zero]
      exact ih (i + 1)
  | cons a w ih =>
    rw [List.cons_append, firstIndexCount_cons, firstIndexCount_cons, ih,
      subsequenceCount_append_skip _ _ (fun a ha => hv a (List.mem_cons_of_mem _ ha))]

private theorem subsequenceCount_leading_run_append_skip [DecidableEq A] (z b : A)
    (v : List A) (hv : ∀ a ∈ b :: v, a ≠ z) (runs : List (LabelRun z)) (r : ℕ) :
    subsequenceCount (z :: b :: v) (runs.flatMap (runLabels z) ++ List.replicate r z) =
      subsequenceCount (z :: b :: v) (runs.flatMap (runLabels z)) := by
  have h₀ := firstIndexCount_runs z b v hv runs 0 0 0
  have h₁ := firstIndexCount_runs z b v hv runs r 0 0
  simp only [List.replicate_zero, List.append_nil, Nat.add_zero, Nat.zero_mul] at h₀
  simp only [Nat.add_zero, Nat.zero_mul, firstIndexCount_append_skip z b v hv] at h₁
  exact Nat.add_left_cancel (h₁.symm.trans h₀)

private theorem language_of_cappedRuns {L : A → Language α} {z : A} {R : ℕ}
    {G : CappedRun z R → Language α}
    (hG : ∀ a w, w ∈ G a ↔ ∃ k, min k R = a.1.val ∧
      w ∈ wordLanguage L (runLabels z (k, a.2)))
    (cs : List (CappedRun z R)) (w : List α) (hw : w ∈ wordLanguage G cs) :
    ∃ rs : List (LabelRun z), rs.map (capRun z R) = cs ∧
      w ∈ wordLanguage L (rs.flatMap (runLabels z)) := by
  induction cs generalizing w with
  | nil => exact ⟨[], rfl, hw⟩
  | cons c cs ih =>
    obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hw
    obtain ⟨k, hk, hxr⟩ := (hG c x).mp hx
    obtain ⟨rs, hrs, hyr⟩ := ih y hy
    refine ⟨(k, c.2) :: rs, ?_, ?_⟩
    · simp only [List.map_cons, hrs]
      exact congrArg (· :: cs) (Prod.ext (Fin.ext hk) rfl)
    · rw [List.flatMap_cons, wordLanguage_append]
      exact Language.append_mem_mul hxr hyr

private theorem language_le_cappedRuns {L : A → Language α} {z : A} {R : ℕ}
    {G : CappedRun z R → Language α}
    (hG : ∀ a w, w ∈ G a ↔ ∃ k, min k R = a.1.val ∧
      w ∈ wordLanguage L (runLabels z (k, a.2)))
    (rs : List (LabelRun z)) (w : List α)
    (hw : w ∈ wordLanguage L (rs.flatMap (runLabels z))) :
    w ∈ wordLanguage G (rs.map (capRun z R)) := by
  induction rs generalizing w with
  | nil => exact hw
  | cons r rs ih =>
    rw [List.flatMap_cons, wordLanguage_append] at hw
    obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hw
    exact Language.append_mem_mul ((hG _ _).mpr ⟨r.1, rfl, hx⟩) (ih y hy)

/-- For a pattern starting with the skipped label and avoiding that label thereafter,
the two shorter index sums give the modular fibers. -/
theorem fibersAtMost_leading_of_runGrouping {A α : Type u} [DecidableEq A]
    {L : A → Language α} (hL : IsLabelCode L) {z b : A} (v : List A)
    (hv : ∀ a ∈ b :: v, a ≠ z) (hz : AtMost 0 (L z)∗)
    {R m : ℕ} [NeZero m] {G : CappedRun z R → Language α}
    (hG : ∀ a w, w ∈ G a ↔ ∃ k, min k R = a.1.val ∧
      w ∈ wordLanguage L (runLabels z (k, a.2)))
    (h₀ : FibersAtMost 1 L (fun w => (firstIndexCount (b :: v) w 0 : ZMod m)))
    (h₁ : FibersAtMost 1 G (fun w => (firstIndexCount (b :: v) (w.map fun c => c.2.val) 0 : ZMod m))) :
    FibersAtMost 1 L (fun w => (subsequenceCount (z :: b :: v) w : ZMod m)) := by
  let X (r : ZMod m) := labeledFiber L (fun w => (firstIndexCount (b :: v) w 0 : ZMod m)) r
  let Y (r : ZMod m) := labeledFiber G
    (fun w => (firstIndexCount (b :: v) (w.map fun c => c.2.val) 0 : ZMod m)) r
  let complete (r : ZMod m) :=
    ⨆ rs : {rs : ZMod m × ZMod m // rs.1 - rs.2 = r}, X rs.val.1 ⊓ Y rs.val.2
  have hComplete (r : ZMod m) : AtMost 1 (complete r) :=
    AtMost.iSup fun rs => (h₀ rs.val.1).inf (h₁ rs.val.2)
  have e (rs : List (LabelRun z)) :
      (subsequenceCount (z :: b :: v) (rs.flatMap (runLabels z)) : ZMod m) =
        (firstIndexCount (b :: v) (rs.flatMap (runLabels z)) 0 : ZMod m) -
          (firstIndexCount (b :: v) (rs.map fun c => c.2.val) 0 : ZMod m) := by
    have h := firstIndexCount_runs z b v hv rs 0 0 0
    simp only [List.replicate_zero, List.append_nil, Nat.zero_mul, Nat.add_zero] at h
    have hh := congrArg (fun x : ℕ => (x : ZMod m)) h
    push_cast at hh
    linear_combination -hh
  intro r
  have eq : labeledFiber L (fun w => (subsequenceCount (z :: b :: v) w : ZMod m)) r =
      complete r * (L z)∗ := by
    ext w
    rw [mem_labeledFiber, Language.mem_mul]
    constructor
    · rintro ⟨p, hp, he⟩
      obtain ⟨rs, n, h⟩ := exists_labelRuns z p
      rw [h, wordLanguage_append] at hp
      obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hp
      rw [h, subsequenceCount_leading_run_append_skip z b v hv, e] at he
      have hMap :
          ((rs.map (capRun z R)).map fun c => c.2.val) = rs.map fun c => c.2.val := by
        simp only [List.map_map, Function.comp_def, capRun]
      refine ⟨x, Language.mem_iSup.mpr
        ⟨⟨((firstIndexCount (b :: v) (rs.flatMap (runLabels z)) 0 : ZMod m),
           (firstIndexCount (b :: v) (rs.map fun c => c.2.val) 0 : ZMod m)), he⟩,
           ⟨_, hx, rfl⟩, ?_⟩, y, ?_, rfl⟩
      · exact ⟨rs.map (capRun z R), language_le_cappedRuns hG rs x hx, by simp only [hMap]⟩
      · rw [wordLanguage_replicate] at hy
        rw [Language.kstar_eq_iSup_pow, Language.mem_iSup]
        exact ⟨n, hy⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨⟨t, ht⟩, hx, hy₀⟩ := Language.mem_iSup.mp hx
      obtain ⟨cs, hc, he₁⟩ := (show x ∈ Y t.2 from hy₀)
      obtain ⟨rs, hr, hrw⟩ := language_of_cappedRuns hG cs x hc
      have he₀ := (hL.mem_labeledFiber hrw (fun w => (firstIndexCount (b :: v) w 0 : ZMod m))
        t.1).mp hx
      change (firstIndexCount (b :: v) (cs.map fun c => c.2.val) 0 : ZMod m) = t.2 at he₁
      simp only [← hr, List.map_map, Function.comp_def, capRun] at he₁
      have hz := (Language.mem_iSup (l := fun n : ℕ => (L z) ^ n)).mp
        ((Language.kstar_eq_iSup_pow (L z)) ▸ hy)
      obtain ⟨n, hn⟩ := hz
      refine ⟨rs.flatMap (runLabels z) ++ List.replicate n z, ?_, ?_⟩
      · rw [wordLanguage_append, wordLanguage_replicate]
        exact Language.append_mem_mul hrw hn
      · rw [subsequenceCount_leading_run_append_skip z b v hv, e, he₀, he₁]
        exact ht
  rw [eq]
  exact (hComplete _).mul (hz.mono (by decide))

end StarHeight
