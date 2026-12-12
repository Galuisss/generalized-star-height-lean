module

public import StarHeight.StageBlocks
public import StarHeight.CountsPatternBad
public import StarHeight.CountsPatternGood

/-! Theorem 14.1 and Corollary 14.2. -/

@[expose] public section
open scoped Computability Classical
namespace StarHeight
universe u
variable {α A E : Type u} {R d n m b : ℕ}

private theorem good_case [Finite E] [DecidableEq E] [NeZero m] (hm : 0 < m) (hn : 2 ≤ n)
    (H : Enough α n m R d b) (T : CountTower α R A) (hd : T.depth ≤ d)
    {f : E → List A} (hf : Prepared T f b) (v : List E) (hv : v.length = n)
    (hg : ∃ z ∈ v, IsPrimitiveWord (T.wordRep (f z))) :
    FibersAtMost 1 (fun a => T.expands (f a)) (fun w => (subsequenceCount v w : ZMod m)) := by
  have h0 := (H.sync T (hd.trans (Nat.le_succ _)) hf.valid).1
  exact fibersAtMost_pattern_with_good hm hn (hf.code.label T)
    (fun _ => atMost_wordLanguage h0 _) (fun a => T.wordRep (f a))
    (H.ordinary hm hf.valid hd hf.code) (H.indexed hm hf.valid hd hf.code)
    (H.regroup hm hf.valid hd hf.code hf.avoid) v hv hg

theorem pattern_step (hm : 0 < m) (hn : 2 ≤ n) : Step α n m := by
  intro A E _ _ R d b H T hd f hp v hv
  have : NeZero m := ⟨hm.ne'⟩
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hv) with h|h
  · exact H.ordinary hm hp.1.valid hd hp.1.code v h
  have h0 := (H.sync T (hd.trans (Nat.le_succ _)) hp.1.valid).1
  refine fibersAtMost_pattern_of_packets (hp.1.code.label T) (fun _ => atMost_wordLanguage h0 _)
    (fun a => T.wordRep (f a)) (fun _ => T.wordRep_mem _) hm (by omega)
    (good_case hm hn H T hd hp.1) ?_ ?_ v h
  · intro a
    simpa only [CodeMap.expands_flatMap] using!
      H.ordinary hm (hp.2 a).valid hd (hp.2 a).code
  · intro a p hl hg
    have hgp : ∃ z ∈ p, IsPrimitiveWord (T.wordRep ((packetLabels a m z).flatMap f)) := by
      simpa only [CodeMap.rep_flatMap] using hg
    simpa only [CodeMap.expands_flatMap] using! good_case hm hn H T hd (hp.2 a) p hl hgp

variable [Finite α]

/-- Theorem 14.1 with independent position moduli. -/
theorem positionCounts : PositionCounts α :=
  positionCounts_of_steps fun _ _ hm hn => pattern_step hm hn

theorem atMost_one_positionSubsequenceCount_fiber {P : Language α} (hp : IsPrefixCode P)
    (hf : FinLang P) (v : List (Codeword P × ℕ × ℕ)) (hv : ∀ t ∈ v, 0 < t.2.1)
    {m : ℕ} (hm : 0 < m) (r : ℕ) :
    AtMost 1 (positionSubsequenceCountFiber P v m r) :=
  positionCounts _ hp hf v hv m hm r

theorem atMost_one_subsequenceCount_fiber {P : Language α} (hp : IsPrefixCode P)
    (hf : FinLang P) (v : List (Codeword P)) {m : ℕ} (hm : 0 < m) (r : ℕ) :
    AtMost 1 (subsequenceCountFiber P v m r) := by
  have h := atMost_one_positionSubsequenceCount_fiber hp hf (v.map (fun a => (a,1,0)))
    (by intro x hx; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; exact Nat.one_pos) hm r
  simpa only [positionSubsequenceCountFiber,CodeMap.phase_free,subsequenceCountFiber] using h

variable {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]

/-- Corollary 14.2, products with phase-dependent factors in the prefix-code parsing. -/
theorem periodic_nilpotent {P : Language α} (hp : IsPrefixCode P) (hf : FinLang P)
    {d : ℕ} (hd : 0 < d) (σ : Fin d → Codeword P → G) (g : G) :
    AtMost 1 (parsedFiber P (periodicProduct hd σ) g) :=
  positionCounts.periodic hp hf hd σ g

/-- Corollary 14.2, arbitrary recognizing sets in a finite nilpotent group. -/
theorem recognized_nilpotent (T : FreeMonoid α →* G) (F : Set G) :
    AtMost 1 ({w | T (FreeMonoid.ofList w) ∈ F} : Language α) :=
  positionCounts.recognized T F

end StarHeight
