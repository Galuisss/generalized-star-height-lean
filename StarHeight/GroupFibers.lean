module

public import StarHeight.Nilpotent

/-! Reduction of the periodic and ordinary group statements of Corollary 14.2
to the position-count statement of Theorem 14.1. -/

@[expose] public section

open scoped Computability
namespace StarHeight
open scoped Classical
variable {α A G : Type*} {P : Language α} [Group G] [Finite G]

namespace Nilpotent

variable [DecidableEq A] (hP : IsPrefixCode P) (hp : Set.Finite (P : Set (List α)))
    (read : List (Codeword P) → List A)

include hP hp in
theorem CountLinear.fibers {p : ℕ} [Fact p.Prime]
    (hc : ∀ v r, AtMost 1 (parsedFiber P (fun w => (subsequenceCount v (read w) : ZMod p)) r))
    {f : List A → ZMod p} (hf : CountLinear p f) (r : ZMod p) :
    AtMost 1 (parsedFiber P (fun w => f (read w)) r) := by
  induction hf generalizing r with
  | term a v =>
    exact AtMost.parsedFiber_finite_map hP (ι := Unit) (A := fun _ => ZMod p)
      (f := fun _ w => (subsequenceCount v (read w) : ZMod p)) (atMost_one_parsingDomain hp)
      (fun _ => hc v) (fun x => a * x ()) r
  | @add f g _ _ ih ik =>
    refine AtMost.parsedFiber_finite_map hP (ι := Bool) (A := fun _ => ZMod p)
      (f := fun i w => if i then f (read w) else g (read w)) (atMost_one_parsingDomain hp)
      ?_ (fun x => x true + x false) r
    intro i
    cases i
    · exact ik
    · exact ih

variable [Finite A]
    (hcount : ∀ (p : ℕ) [Fact p.Prime] (v : List A) (r : ZMod p),
      AtMost 1 (parsedFiber P (fun w => (subsequenceCount v (read w) : ZMod p)) r))

include hP hp hcount in
theorem fiber_pGroup {p : ℕ} [Fact p.Prime] (hg : IsPGroup p G) (σ : A → G) (g : G) :
    AtMost 1 (parsedFiber P (fun w => ((read w).map σ).prod) g) := by
  classical
  let f (x : G) : ZMod p := if x = g then 1 else 0
  have ht := (countLinear_of_pGroup hg σ f).fibers hP hp read (hcount p) 1
  convert ht using 1
  ext w
  simp [mem_parsedFiber,f]

include hP hp hcount in
theorem fiber_nilpotent [Group.IsNilpotent G] (σ : A → G) (g : G) :
    AtMost 1 (parsedFiber P (fun w => ((read w).map σ).prod) g) := by
  classical
  let e := Sylow.directProductOfNormal (G := G) (fun _ => inferInstance)
  let I := ↥(Nat.card G).primeFactors
  let H (i : I) (S : Sylow i.val G) := ↥(S : Subgroup G)
  let φ (i : I) (S : Sylow i.val G) : G →* H i S :=
    (Pi.evalMonoidHom (H i) S).comp
      ((Pi.evalMonoidHom (fun i : I => ∀ S : Sylow i.val G, H i S) i).comp e.symm.toMonoidHom)
  let f (i : I) (S : Sylow i.val G) (w : List (Codeword P)) :=
    φ i S ((read w).map σ).prod
  have hs (i : I) (S : Sylow i.val G) (r : H i S) : AtMost 1 (parsedFiber P (f i S) r) := by
    have : Fact (Nat.Prime i.val) := ⟨Nat.prime_of_mem_primeFactors i.property⟩
    simp only [f,map_list_prod,List.map_map]
    exact fiber_pGroup hP hp read hcount S.isPGroup' _ _
  have hall (i : I) (r : ∀ S : Sylow i.val G, H i S) :
      AtMost 1 (parsedFiber P (fun w S => f i S w) r) :=
    AtMost.parsedFiber_finite_map hP (f := f i) (atMost_one_parsingDomain hp) (hs i) id r
  have ht := AtMost.parsedFiber_finite_map hP (f := fun i w S => f i S w)
    (atMost_one_parsingDomain hp) hall e g
  change AtMost 1 (parsedFiber P (fun w => e (e.symm ((read w).map σ).prod)) g) at ht
  simpa only [MulEquiv.apply_symm_apply] using ht

end Nilpotent

/-- Each position may use its own positive modulus. -/
def PositionCounts (α : Type*) : Prop :=
  ∀ P : Language α, IsPrefixCode P → Set.Finite (P : Set (List α)) →
    ∀ v : List (Codeword P × ℕ × ℕ), (∀ t ∈ v, 0 < t.2.1) →
    ∀ m, 0 < m → ∀ r, AtMost 1 (positionSubsequenceCountFiber P v m r)

def indexed {d : ℕ} (hd : 0 < d) (w : List A) : List (A × Fin d) :=
  w.zipIdx.map (fun a => (a.1,⟨a.2 % d,Nat.mod_lt _ hd⟩))

def periodicProduct {d : ℕ} (hd : 0 < d) (σ : Fin d → Codeword P → G)
    (w : List (Codeword P)) : G :=
  ((indexed hd w).map (fun a => σ a.2 a.1)).prod

theorem PositionCounts.periodic [Group.IsNilpotent G] (counts : PositionCounts α)
    (hP : IsPrefixCode P) (hp : Set.Finite (P : Set (List α))) {d : ℕ} (hd : 0 < d)
    (σ : Fin d → Codeword P → G) (g : G) :
    AtMost 1 (parsedFiber P (periodicProduct hd σ) g) := by
  classical
  have : Finite (Codeword P) := hp.to_subtype
  refine Nilpotent.fiber_nilpotent hP hp (indexed hd) ?_ (fun a => σ a.2 a.1) g
  intro p hprime v r
  let u := v.map (fun a => (a.1,d,a.2.val))
  have hu : ∀ t ∈ u, 0 < t.2.1 := by
    intro t ht
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
    exact hd
  have hc := counts P hP hp u hu p hprime.out.pos r.val
  convert hc using 1
  ext w
  simp only [positionSubsequenceCountFiber,mem_parsedFiber]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  rw [show subsequenceCount v (indexed hd a) = positionSubsequenceCount u a from
    subsequenceCount_indexedFin hd v a 0, ← ZMod.val_natCast, (ZMod.val_injective p).eq_iff]

private def letters (α : Type*) : Language α := Set.range (fun a : α => [a])

private theorem code_letters : IsPrefixCode (letters α) := by
  constructor
  · rintro ⟨a,ha⟩
    contradiction
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ h
    exact h.eq_of_length (by simp)

private def ofLetter (a : α) : Codeword (letters α) := ⟨[a],a,rfl⟩

private theorem decode_letters (w : List α) : decode (letters α) (w.map ofLetter) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [decode_cons,ih,ofLetter] at *

private theorem indexed_fst {d : ℕ} (hd : 0 < d) (w : List A) :
    (indexed hd w).map Prod.fst = w := by
  simp [indexed,Function.comp_def]

/-- Ordinary recognition is the one-letter code with constant phase. -/
theorem PositionCounts.recognized [Finite α] [Group.IsNilpotent G] (counts : PositionCounts α)
    (T : FreeMonoid α →* G) (F : Set G) :
    AtMost 1 ({w | T (FreeMonoid.ofList w) ∈ F} : Language α) := by
  let σ : Fin 1 → Codeword (letters α) → G := fun _ v => T (FreeMonoid.ofList v.val)
  have ht (w : List (Codeword (letters α))) :
      periodicProduct Nat.one_pos σ w = T (FreeMonoid.ofList (decode _ w)) := by
    unfold periodicProduct
    rw [show (fun a : Codeword (letters α) × Fin 1 => σ a.2 a.1) =
      (fun a : Codeword (letters α) => T (FreeMonoid.ofList a.val)) ∘ Prod.fst from rfl,
      ← List.map_map, indexed_fst]
    induction w with
    | nil => simp
    | cons a w ih => rw [List.map_cons,List.prod_cons,ih,decode_cons,FreeMonoid.ofList_append,map_mul]
  have eq : ({w | T (FreeMonoid.ofList w) ∈ F} : Language α) =
      ⨆ g : F, parsedFiber (letters α) (periodicProduct Nat.one_pos σ) g.val := by
    apply Language.ext; intro w
    rw [Language.mem_iSup]
    constructor
    · intro hw
      exact ⟨⟨_,hw⟩,w.map ofLetter,decode_letters w,by rw [ht,decode_letters]⟩
    · rintro ⟨g,u,rfl,hu⟩
      rw [ht] at hu
      change T (FreeMonoid.ofList (decode (letters α) u)) ∈ F
      exact hu.symm ▸ g.property
  rw [eq]
  exact AtMost.iSup fun g => counts.periodic code_letters (Set.finite_range _) Nat.one_pos σ g.val

end StarHeight
