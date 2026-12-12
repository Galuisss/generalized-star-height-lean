module

public import StarHeight.Recovery
public import StarHeight.Regular

/-! From two splittings to a language over the original alphabet. -/

@[expose] public section

open scoped Computability
open OAI.GeneralizedStarHeight EpisodeAlgebra RightRegular

namespace StarHeight

variable {α M : Type*} [Monoid M] [Fintype M] (T : FreeMonoid α →* M)

noncomputable def linear (w : List α) : V M →+ V M :=
  (action M (T (FreeMonoid.ofList w))).toAddMonoidHom

/-- The finite data of §2 before the final remainder is appended. -/
structure Splitting (E : Language α) where
  code : IsPrefixCode E
  finite : FinLang E
  D : Language α
  sub : D ≤ E
  shift : List α → V M
  P : V M → Language α
  Q : V M → Language α
  finP : ∀ x, FinLang (P x)
  finQ : ∀ y, FinLang (Q y)
  sound : SplitSound E (AffineRecovery.affine (linear T) shift) P Q
  available : SplitAvailable E D (AffineRecovery.affine (linear T) shift) P Q
  F : Language α
  finF : FinLang F
  inner : InnerData D F (AffineRecovery.affine (linear T) shift) (V M × ZMod 2)

variable {T} {E X : Language α}

theorem Splitting.fiber (s : Splitting T E) (d : M) :
    SharedForm ({w | w ∈ E∗ ∧ T (FreeMonoid.ofList w) = d} : Language α) := by
  classical
  rw [← graph_fiber]
  change SharedForm (graph E (fun w => linear T w) (basis M 1) (basis M d))
  rw [AffineRecovery.recovery s.code.toOAI le_rfl (linear T) s.shift]
  have hd : IsPrefixCode s.D := ⟨fun h => s.code.nonempty (s.sub h),
    fun hu hv => s.code.prefix_free (s.sub hu) (s.sub hv)⟩
  have hg := outer_split s.code s.finite s.sub s.finF s.P s.Q s.finP s.finQ
    s.sound s.available (s.inner.graph_test hd)
  exact .iSup fun c => .inf (hg _ _) (hg _ _)

/-- The same assembly works on a domain when it contains a bounded set of required tails. -/
theorem Splitting.restrict (s : Splitting T E) (hX : SharedForm X)
    (R : Language α) (hr : FinLang R) (cover : X ≤ E∗ * R) (F : Set M) :
    SharedForm (X ⊓ ({w | T (FreeMonoid.ofList w) ∈ F} : Language α)) := by
  classical
  let A (d : M) : Language α := {w | w ∈ E∗ ∧ T (FreeMonoid.ofList w) = d}
  let B (d : M) : Language α := {w | w ∈ R ∧ T (FreeMonoid.ofList w) = d}
  let I := {p : M × M // p.1 * p.2 ∈ F}
  have he : X ⊓ ({w | T (FreeMonoid.ofList w) ∈ F} : Language α) =
      X ⊓ (⨆ p : I, A p.val.1 * B p.val.2) := by
    ext w
    simp only [Language.mem_inf,Language.mem_iSup,Language.mem_mul]
    constructor
    · rintro ⟨hx,ht⟩
      obtain ⟨a,ha,b,hb,rfl⟩ := Language.mem_mul.mp (cover hx)
      refine ⟨hx,⟨(T (FreeMonoid.ofList a),T (FreeMonoid.ofList b)),?_⟩,a,⟨ha,rfl⟩,b,⟨hb,rfl⟩,rfl⟩
      exact (map_mul T (FreeMonoid.ofList a) (FreeMonoid.ofList b)) ▸ ht
    · rintro ⟨hx,p,a,⟨_,ha⟩,b,⟨_,hb⟩,rfl⟩
      refine ⟨hx,?_⟩
      change T (FreeMonoid.ofList a * FreeMonoid.ofList b) ∈ F
      rw [map_mul,ha,hb]
      exact p.property
  rw [he]
  exact hX.inf (.iSup fun p => .mul (s.fiber p.val.1)
    (.finite (hr.subset fun _ h => h.1)))

theorem Splitting.recognized (s : Splitting T E) (hr : FinLang (remainder E)) (F : Set M) :
    SharedForm ({w | T (FreeMonoid.ofList w) ∈ F} : Language α) := by
  have ht : SharedForm (⊤ : Language α) := by
    simpa using (Generated.compl (C := SharedBase)
      (Generated.finite (show FinLang (⊥ : Language α) from fin_zero)))
  have hc : (⊤ : Language α) ≤ E∗ * remainder E := by
    intro w _
    obtain ⟨es,r,hes,hr,hw⟩ := factor_remainder s.code.nonempty w
    exact Language.mem_mul.mpr ⟨_,Language.join_mem_kstar hes,r,hr,hw.symm⟩
  have hh := s.restrict ht _ hr hc F
  exact (congrArg SharedForm (show (⊤ : Language α) ⊓ ({w | T (FreeMonoid.ofList w) ∈ F} : Language α) = _ from top_inf_eq _)).mp hh

/-- The construction target of §§3–12. It suffices to treat monoids in Type 0. -/
def HasSplittings (α : Type*) : Prop :=
  ∀ (M : Type) [Monoid M] [Fintype M] (T : FreeMonoid α →* M),
    ∃ E : Language α, Nonempty (Splitting T E) ∧ FinLang (remainder E)

theorem HasSplittings.form (h : HasSplittings α) (L : Language α) (hL : L.IsRegular) :
    SharedForm L := by
  obtain ⟨M,hm,hf,T,F,hT⟩ := FiniteRecognition.of_regular hL
  obtain ⟨E,⟨s⟩,hr⟩ := h M T
  exact (Language.ext hT).symm ▸ s.recognized hr F

theorem HasSplittings.normal (h : HasSplittings α) (L : Language α) (hL : L.IsRegular) :
    NormalForm L := SharedForm.normal (h.form L hL)

theorem HasSplittings.height_two (h : HasSplittings α) (L : Language α) (hL : L.IsRegular) :
    AtMost 2 L := NormalForm.height_two (h.normal L hL)

theorem HasSplittings.height_one_iff (h : HasSplittings α) : HeightOne α ↔ HeightOneTests α :=
  ⟨HeightOne.tests, fun ht L hL => ht.apply (h.form L hL)⟩

end StarHeight
