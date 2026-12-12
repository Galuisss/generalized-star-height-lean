module

public import StarHeight.Stages

/-! Make all shorter-pattern calls at a single cutoff. -/

@[expose] public section
open List Filter
open scoped Computability

namespace StarHeight
universe u
variable {α A E : Type u}
variable {n m R d b : ℕ}

private theorem count_one [DecidableEq E] (a : E) (x : List E) :
    subsequenceCount [a] x = labelCount a x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [subsequenceCount_cons,ih]
    simp [labelCount,subsequenceCount,List.countP_cons]

theorem low_counts [Finite E] [DecidableEq E] {T : CountTower α R A} (hm : 0 < m)
    (hs : T.StarsAtMost (m*b)) {f : E → List A} (h : CodeMap f b) :
    OrdinaryCountsBelow 2 m (fun e => T.expands (f e)) := by
  have h0 (a) := atMost_wordLanguage hs.1 (f a)
  have : NeZero m := ⟨hm.ne'⟩
  intro v hv
  match v with
  | [] =>
    have hd := atMost_labeledDomain h0
    intro r
    simpa [subsequenceCount, CountTower.expands] using atMost_labeledFiber_const hd (1 : ZMod m) r
  | [a] =>
    simp_rw [count_one]
    apply fibersAtMost_labelCount (h.label T) h0 (fun e => T.wordRep (f e))
      (fun _ => T.wordRep_mem _) hm
    intro v hv hp
    rw [← CodeMap.rep_flatMap] at hp
    rw [← CodeMap.expands_flatMap]
    exact hs.2 _ ((length_flatMap_le_mul v f b (fun i _ => h.bound i)).trans
      (Nat.mul_le_mul_right _ hv)) hp
  | _ :: _ :: _ => simp at hv

theorem uniform_low [Finite α] (hm : 0 < m) (hn : n ≤ 2) : UniformStage α n m := by
  intro d f hf
  filter_upwards [CountTower.eventually_sync (α := α) d hf
    ((PolynomialBound.const m).mul hf)] with t ht
  intro A E _ _ T hd hv f h v hl
  exact low_counts hm (ht T hd hv) h v (hl.trans_le hn)

/-- Uniformity for shorter patterns and for all relabeled codes needed by the
next induction step. The depth parameter includes one additional grouping. -/
structure Enough (α : Type u) (n m R d b : ℕ) : Prop where
  pos : 1 ≤ b
  sync : ∀ {A : Type u} (T : CountTower α R A), T.depth ≤ d+1 → T.Valid b → T.StarsAtMost b
  shorter : Stage α n m R (d+1) (m*b)

namespace Enough
variable [Finite E] [DecidableEq E] [NeZero m] {T : CountTower α R A} {f : E → List A}

omit [NeZero m] in
theorem ordinary (H : Enough α n m R d b) (hm : 0 < m) (hv : T.Valid b)
    (hd : T.depth ≤ d) (hf : CodeMap f b) :
    OrdinaryCountsBelow n m (fun e => T.expands (f e)) :=
  H.shorter T (hd.trans (Nat.le_succ _))
    (hv.mono (Nat.le_mul_of_pos_left _ hm)) _ (hf.mono (Nat.le_mul_of_pos_left _ hm))

theorem indexed (H : Enough α n m R d b) (hm : 0 < m) (hv : T.Valid b)
    (hd : T.depth ≤ d) (hf : CodeMap f b) :
    IndexedCountsBelow n m m hm (fun e => T.expands (f e)) :=
  Stage.indexed H.shorter (hd.trans (Nat.le_succ _)) hv
    (H.sync T (hd.trans (Nat.le_succ _)) hv).1 hf hm

theorem regroup (H : Enough α n m R d b) (hm : 0 < m) (hv : T.Valid b)
    (hd : T.depth ≤ d) (hf : CodeMap f b)
    (avoid : ∀ e, ∀ u ∈ T.skippedReps, ¬ (T.wordRep (f e)).IsRotated u)
    (z : E) (hz : IsPrimitiveWord (T.wordRep (f z))) :
    ∃ (r : ℕ) (G : (Fin (r+1) × {a : E // a ≠ z}) → Language α),
      IsLabelCode G ∧ (∀ c, AtMost 0 (G c)) ∧
      (∀ c w, w ∈ G c ↔ ∃ k, min k r = c.1.val ∧
        w ∈ wordLanguage (fun a => T.expands (f a)) (runLabels z (k,c.2))) ∧
      AtMost 0 (T.expands (f z))∗ ∧ IndexedCountsBelow n m m hm G := by
  classical
  let B : Language A := Set.range f
  let g (i : E) : Codeword B := ⟨f i,i,rfl⟩
  have gi : Function.Injective g := fun _ _ h => hf.inj (congrArg Subtype.val h)
  let U := T.step B hf.code (g z)
  have hU : U.Valid b := by
    refine ⟨hv,Set.finite_range _,?_,hz,avoid z⟩
    rintro _ ⟨i,rfl⟩
    exact hf.bound i
  have hd' : U.depth ≤ d+1 := Nat.succ_le_succ hd
  have h0 := (H.sync U hd' hU).1
  let l : (Fin (R+1) × {a : E // a ≠ z}) → Fin (R+1) × {a : Codeword B // a ≠ g z} :=
    fun c => (c.1,⟨g c.2.val,fun h => c.2.property (gi h)⟩)
  have hi : Function.Injective l := by
    intro x y he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg (fun v => v.2.val) he
    exact Prod.ext h1 (Subtype.ext (gi h2))
  have hcode := CodeMap.singleton hi H.pos
  let G (c : (Fin (R+1) × {a : E // a ≠ z})) := U.labelLanguage (l c)
  refine ⟨R,G,?_,fun c => h0 _,?_,
    (H.sync T (hd.trans (Nat.le_succ _)) hv).2 _ (hf.bound z) hz,?_⟩
  · simpa only [CountTower.expands,wordLanguage_cons,wordLanguage_nil,mul_one] using hcode.label U
  · intro c w
    change w ∈ (T.step B hf.code (g z)).labelLanguage (l c) ↔ _
    rw [CountTower.expands_step]
    simp only [runLabels,wordLanguage_append,wordLanguage_replicate,wordLanguage_cons,
      wordLanguage_nil,mul_one,CountTower.expands_append,CountTower.expands_power,g,l]
  · have h := Stage.indexed H.shorter hd' hU h0 hcode hm
    simpa only [CountTower.expands,wordLanguage_cons,wordLanguage_nil,mul_one] using h

end Enough

def stepBound (m d b R : ℕ) : ℕ :=
  1 + b + m * (CountTower.groupLengthBound m d b b R * b)

theorem eventually_enough [Finite α] (h : UniformStage α n m)
    (d : ℕ) (f : ℕ → ℕ) (hf : PolynomialBound f) :
    ∀ᶠ t in atTop, Enough α n m (2^t) d (stepBound m d (f t) (2^t)) := by
  let g (t : ℕ) := stepBound m d (f t) (2^t)
  have hg : PolynomialBound g := ((PolynomialBound.const 1).add hf).add
    ((PolynomialBound.const m).mul ((hf.group m d).mul hf))
  filter_upwards [CountTower.eventually_sync (α := α) (d+1) hg hg,
    h (d+1) _ ((PolynomialBound.const m).mul hg)] with t hs hc
  exact ⟨by unfold stepBound;omega,hs,hc⟩

end StarHeight
