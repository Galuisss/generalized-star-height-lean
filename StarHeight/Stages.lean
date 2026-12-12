module

public import StarHeight.CodeMaps
public import StarHeight.CountsInduction
public import StarHeight.GroupLength
public import StarHeight.GroupFibers

/-! Uniform quantifiers for the pattern induction and transfer to indexed counts. -/

@[expose] public section

open List Filter
namespace StarHeight
universe u
variable {α A E : Type u} {R b d m n L : ℕ}

theorem PolynomialBound.group (m d : ℕ) {f : ℕ → ℕ} (hf : PolynomialBound f) :
    PolynomialBound (fun t => CountTower.groupLengthBound m d (f t) (f t) (2^t)) := by
  have hb := (const 1).max hf
  have hl : PolynomialBound (fun t => Nat.log 2 (Max.max 1 (f t))) :=
    hb.of_le fun _ => Nat.log_le_self _ _
  have he : PolynomialBound (fun t => Nat.log 2 (2^t+1)) := by
    apply (linear.add (const 1)).of_le
    intro t
    have h : 2^t + 1 ≤ 2^(t+1) := by
      rw [pow_succ]
      have : 0 < 2^t := by positivity
      omega
    exact (Nat.log_mono_right h).trans_eq (Nat.log_pow (by decide) _)
  exact (const m).mul (((const 2).mul ((((const d).mul hb).mul (hb.pow d)).mul
    ((const d).mul ((hl.add he).add (const 2))))).add (const 4))

theorem groupBound_mono {d' : ℕ} (hd : d ≤ d') :
    CountTower.groupLengthBound m d b b R ≤ CountTower.groupLengthBound m d' b b R := by
  unfold CountTower.groupLengthBound
  have hx := Nat.pow_le_pow_right (show 0 < max 1 b by omega) hd
  gcongr

/-- At a fixed cutoff and fixed depth and length bounds, the grouping operation
can be chosen separately for each code. -/
theorem CodeMap.choose_blocks {T : CountTower α R A} {f : E → List A} (h : CodeMap f b)
    (ht : T.Valid b) (hd : T.depth ≤ d) (hm : 0 < m) :
    ∃ ℓ, 0 < ℓ ∧ ℓ ≤ CountTower.groupLengthBound m d b b R ∧
      ∀ w : List E, w ≠ [] → ℓ ∣ w.length → ∀ z ∈ T.skippedReps,
        ¬ (T.wordRep (w.flatMap f)).IsRotated z := by
  let B : Language A := Set.range f
  let g (i : E) : Codeword B := ⟨f i,i,rfl⟩
  have hb : ∀ w ∈ B, w.length ≤ b := by
    rintro _ ⟨i,rfl⟩
    exact h.bound i
  obtain ⟨ℓ,hℓ,_,hu,hrot⟩ := T.exists_group_length B ht h.code hb hm
  refine ⟨ℓ,hℓ,hu.trans (groupBound_mono hd),?_⟩
  intro w hw he z hz
  have hh := hrot (w.map g) (by simpa) (by simpa) z hz
  rw [decode,List.map_map] at hh
  simpa only [Function.comp_def,g,flatMap_def] using hh

/-- Uniformity includes the final label alphabet and its concrete indexing. -/
def Stage (α : Type u) (n m R d b : ℕ) : Prop :=
  ∀ {A E : Type u} [Finite E] [DecidableEq E] (T : CountTower α R A),
    T.depth ≤ d → T.Valid b → ∀ f : E → List A, CodeMap f b →
      OrdinaryCountsBelow n m (fun a => T.expands (f a))

def UniformStage (α : Type u) (n m : ℕ) : Prop :=
  ∀ d : ℕ, ∀ f : ℕ → ℕ, PolynomialBound f →
    ∀ᶠ t in atTop, Stage α n m (2^t) d (f t)

theorem Stage.mono (h : Stage α n m R d b) {b' d' : ℕ} (hb : b' ≤ b) (hd : d' ≤ d) :
    Stage α n m R d' b' := by
  intro A E _ _ T hD hv f hf
  exact h T (hD.trans hd) (hv.mono hb) f (hf.mono hb)

theorem Stage.indexed [Finite E] [DecidableEq E] [NeZero m]
    (h : Stage α n m R d (m*b)) {T : CountTower α R A} (hd : T.depth ≤ d) (ht : T.Valid b)
    (hs : ∀ a, AtMost 0 (T.labelLanguage a)) {f : E → List A}
    (hf : CodeMap f b) (hm : 0 < m) :
    IndexedCountsBelow n m m hm (fun a => T.expands (f a)) := by
  intro v hv
  have hb := hf.combine (CodeMap.blocks hm)
  have ho := h T hd (ht.mono (Nat.le_mul_of_pos_left b hm)) _ hb
  let p := v.map (fun a => (a.1,m,a.2.val))
  have hh : FibersAtMost 1 (fun a => T.expands (f a))
      (fun w => (positionSubsequenceCount p w : ZMod m)) := by
    refine fibersAtMost_positionSubsequenceCount_of_fullBlocks (hf.label T)
      (fun _ => atMost_wordLanguage hs _) hm p ?_ ?_
    · intro a ha
      obtain ⟨_,_,rfl⟩ := mem_map.mp ha
      exact dvd_refl _
    · intro w hw
      simp only [p,length_map] at hw
      simpa only [CodeMap.expands_flatMap] using ho w (hw.trans_lt hv)
  have he (w : List E) : subsequenceCount v (readPhase hm w) =
      positionSubsequenceCount p w := subsequenceCount_indexedFin hm v w 0
  simp_rw [he]
  exact hh

theorem Stage.positionCounts (h : ∀ m, 0 < m → ∀ n, UniformStage α n m) :
    PositionCounts α := by
  classical
  intro P hp hf v hv m hm r
  have : NeZero m := ⟨hm.ne'⟩
  have : Finite (Codeword P) := hf.to_subtype
  let b := hf.toFinset.sup List.length
  have hb : CodeMap (fun a : Codeword P => a.val) b :=
    ⟨fun a he => hp.nonempty (he ▸ a.property),
      fun a b h => Subtype.ext (hp.prefix_free a.property b.property h),
      fun a => Finset.le_sup (f := List.length) (hf.mem_toFinset.mpr a.property)⟩
  let k := (v.map (fun p => p.2.1)).prod
  have hk : 0 < k := List.prod_pos (by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    exact hv p hp)
  have hd (p) (h : p ∈ v) : p.2.1 ∣ k :=
    List.dvd_prod (List.mem_map_of_mem (f := fun p => p.2.1) h)
  obtain ⟨t,ht⟩ := (h m hm (v.length+1) 0 _ (PolynomialBound.const (k*b))).exists
  let T : CountTower α (2^t) α := .letters
  have ho := ht T le_rfl (by trivial) _ (hb.combine (CodeMap.blocks hk))
  have hc := fibersAtMost_positionSubsequenceCount_of_fullBlocks (hb.label T)
    (fun a => atMost_wordLanguage (fun x => AtMost.letter (n := 0) x) a.val)
    (m := m) hk v hd (fun p h => by
      simpa only [CodeMap.expands_flatMap] using ho p (Nat.lt_succ_of_le h))
  have he (x : List (Codeword P)) : wordLanguage (fun a => T.expands (a.val : List α)) x =
      ({decode P x} : Language α) := by
    rw [← CodeMap.expands_flatMap T Subtype.val]
    exact CountTower.expands_letters _
  by_cases hr : r < m
  · convert hc (r : ZMod m) using 1
    apply Language.ext
    intro w
    change (∃ x, decode P x = w ∧ positionSubsequenceCount v x % m = r) ↔
      ∃ x, w ∈ wordLanguage (fun a : Codeword P => T.expands a.val) x ∧
        (positionSubsequenceCount v x : ZMod m) = r
    apply exists_congr
    intro x
    rw [he,← (ZMod.val_injective m).eq_iff,ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt hr]
    exact and_congr eq_comm Iff.rfl
  · have hz : positionSubsequenceCountFiber P v m r = 0 := by
      apply Language.ext
      intro w
      exact ⟨fun ⟨x,_,h⟩ => (hr (h ▸ Nat.mod_lt _ hm)).elim,False.elim⟩
    rw [hz]
    exact .zero

end StarHeight
