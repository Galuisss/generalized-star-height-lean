module

public import StarHeight.Bounds
public import StarHeight.CountsRuns
public import StarHeight.GroupLengthTower

/-! Prefix codes with an explicit label alphabet. Using the labels avoids
reindexing the patterns each time the code is regrouped. -/

@[expose] public section

open List
open scoped Computability

namespace StarHeight
universe u
variable {α A E F : Type u} {R b c m : ℕ}

structure CodeMap (f : E → List A) (b : ℕ) : Prop where
  nonempty : ∀ e, f e ≠ []
  free : ∀ i j, f i <+: f j → i = j
  bound : ∀ e, (f e).length ≤ b

namespace CodeMap
variable {f : E → List A}

theorem inj (h : CodeMap f b) : Function.Injective f :=
  fun i j e => h.free i j (e ▸ prefix_rfl)

theorem code (h : CodeMap f b) : IsPrefixCode (Set.range f : Language A) := by
  constructor
  · rintro ⟨x,hx⟩
    exact h.nonempty x hx
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ hp
    exact congrArg f (h.free x y hp)

theorem mono (h : CodeMap f b) (hbc : b ≤ c) : CodeMap f c :=
  ⟨h.nonempty,h.free,fun e => (h.bound e).trans hbc⟩

theorem singleton {g : E → A} (hg : Function.Injective g) (hb : 1 ≤ b) :
    CodeMap (fun i => [g i]) b :=
  ⟨fun _ => by simp,fun _ _ h => hg (List.singleton_injective (h.eq_of_length rfl)),fun _ => hb⟩

theorem combine (h : CodeMap f b) {g : F → List E} (k : CodeMap g c) :
    CodeMap (fun i => (g i).flatMap f) (c * b) := by
  let L := fun i => ({f i} : Language A)
  have hl : IsLabelCode L := by
    refine ⟨fun i hi => h.nonempty i (Eq.symm hi),?_⟩
    rintro i j x y (rfl : x = f i) (rfl : y = f j) hp
    exact ⟨h.free _ _ hp,congrArg f (h.free _ _ hp)⟩
  have hm (l : List E) : l.flatMap f ∈ wordLanguage L l := by
    induction l with
    | nil => rfl
    | cons a l ih => exact Language.append_mem_mul (show f a ∈ L a from rfl) ih
  constructor
  · intro i hi
    exact k.nonempty i (hl.wordLanguage_empty (hi ▸ hm (g i)))
  · intro i j hp
    exact k.free i j (hl.wordLanguage_prefix (hm _) (hm _) hp).1
  · intro i
    exact (length_flatMap_le_mul _ _ b (fun e _ => h.bound e)).trans (Nat.mul_le_mul_right _ (k.bound i))

theorem label (T : CountTower α R A) (h : CodeMap f b) :
    IsLabelCode (fun a => T.expands (f a)) := by
  have ht := T.labelLanguage_isLabelCode
  refine ⟨fun a he => h.nonempty a (ht.wordLanguage_empty he),?_⟩
  intro i j x y hx hy hp
  obtain ⟨hij,he⟩ := ht.wordLanguage_prefix hx hy hp
  exact ⟨h.free _ _ hij,he (congrArg f (h.free _ _ hij))⟩

theorem blocks {d : ℕ} (hd : 0 < d) : CodeMap (fun x : FullBlock E d => x.val) d := by
  refine ⟨?_,fun i j h => Subtype.ext (h.eq_of_length (i.property.trans j.property.symm)),
    fun e => e.property.le⟩
  intro e he
  exact hd.ne' (e.property.symm.trans (congrArg length he))

theorem packets (a : E) (hm : 0 < m) : CodeMap (packetLabels a m) m := by
  refine ⟨packetLabels_nonempty a hm,fun _ _ => packetLabels_prefix_eq a m,?_⟩
  rintro (_ | ⟨i,_⟩)
  · simp [packetLabels]
  · simp [packetLabels]

theorem expands_flatMap (T : CountTower α R A) (f : E → List A) (w : List E) :
    T.expands (w.flatMap f) = wordLanguage (fun a => T.expands (f a)) w :=
  wordLanguage_flatten_map _ _ _

theorem rep_flatMap (T : CountTower α R A) (f : E → List A) (w : List E) :
    T.wordRep (w.flatMap f) = (w.map (fun a => T.wordRep (f a))).flatten := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [flatMap_cons,CountTower.wordRep_append,ih,map_cons,flatten_cons]

theorem phase_free [DecidableEq E] (w v : List E) :
    positionSubsequenceCount (v.map (fun a => (a,1,0))) w = subsequenceCount v w := by
  have he (i) : positionSubsequenceCountFrom (v.map (fun a => (a,1,0))) w i =
      subsequenceCount v w := by
    induction w generalizing v i with
    | nil => cases v <;> simp [subsequenceCount,positionSubsequenceCountFrom]
    | cons a w ih =>
      cases v with
      | nil => simp [positionSubsequenceCountFrom,subsequenceCount]
      | cons b v =>
        rw [map_cons,positionSubsequenceCountFrom_cons,subsequenceCount_cons]
        have hh := ih (b :: v) (i+1)
        rw [map_cons] at hh
        rw [hh,ih]
        simp [Nat.mod_one]
  exact he 0

theorem block_transfer [Finite E] [DecidableEq E] [NeZero m]
    {T : CountTower α R A} (h : CodeMap f b) (ht : ∀ a, AtMost 0 (T.labelLanguage a))
    {d : ℕ} (hd : 0 < d) (v : List E)
    (hh : ∀ p : List (FullBlock E d), p.length ≤ v.length →
      FibersAtMost 1 (fun x => T.expands (x.val.flatMap f))
        (fun w => (subsequenceCount p w : ZMod m))) :
    FibersAtMost 1 (fun a => T.expands (f a)) (fun w => (subsequenceCount v w : ZMod m)) := by
  simp_rw [expands_flatMap] at hh
  simp_rw [← phase_free _ v]
  refine fibersAtMost_positionSubsequenceCount_of_fullBlocks (h.label T)
    (fun _ => atMost_wordLanguage ht _) hd _ ?_ (by simpa)
  intro p hp
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
  exact one_dvd d

end CodeMap
end StarHeight
