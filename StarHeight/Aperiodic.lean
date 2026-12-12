module

public import StarHeight.Returns

/-! Aperiodic deterministic automata recognize star-free languages.
The induction runs over states and distinct transitions on a prefix code.
At a nonidentity transition, regroup inputs at visits to its proper image. -/

@[expose] public section

open scoped Computability
namespace StarHeight

variable {α Q : Type*} (M : DFA α Q)

def Aperiodic : Prop := ∀ w : List α, ∃ n : ℕ,
  (fun q => M.evalFrom q w)^[n+1] = (fun q => M.evalFrom q w)^[n]

namespace Aperiodic

def δ (w : List α) (q : Q) := M.evalFrom q w

def run (X : Language α) (s t : Q) : Language α :=
  {w | w ∈ X ∧ M.evalFrom s w = t}

def Known (X : Language α) (V : Set Q) : Prop :=
  ∀ s ∈ V, ∀ t, AtMost 0 (run M X s t)

def Sends (X : Language α) (V W : Set Q) : Prop :=
  ∀ w ∈ X, Set.MapsTo (δ M w) V W

variable {M} {X Y : Language α} {V W Z : Set Q}

theorem Sends.comp (hx : Sends M X V W) (hy : Sends M Y W Z) : Sends M (X * Y) V Z := by
  rintro _ ⟨u,hu,v,hv,rfl⟩ s hs
  change M.evalFrom s (u ++ v) ∈ Z
  rw [DFA.evalFrom_of_append]
  exact hy v hv (hx u hu hs)

theorem Sends.star (h : Sends M X V V) : Sends M X∗ V V := by
  rintro _ ⟨l,rfl,hl⟩
  induction l with
  | nil => exact fun _ h => h
  | cons a l ih =>
    intro x hs
    change M.evalFrom x (a ++ l.flatten) ∈ V
    rw [DFA.evalFrom_of_append]
    exact ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) (h a (hl _ (by simp)) hs)

theorem Known.add (hx : Known M X V) (hy : Known M Y V) : Known M (X + Y) V := by
  intro s hs t
  have he : run M (X+Y) s t = run M X s t + run M Y s t := by
    apply Language.ext
    intro w
    exact or_and_right
  rw [he]
  exact (hx s hs t).add (hy s hs t)

theorem Known.mul [Finite Q] (hx : Known M X V) (hy : Known M Y W) (hr : Sends M X V W) :
    Known M (X * Y) V := by
  intro s hs t
  have he : run M (X*Y) s t = ⨆ q : W, run M X s q * run M Y q t := by
    apply Language.ext
    intro w
    rw [Language.mem_iSup]
    constructor
    · rintro ⟨⟨u,hu,v,hv,rfl⟩,he⟩
      exact ⟨⟨_,hr u hu hs⟩,Language.append_mem_mul ⟨hu,rfl⟩ ⟨hv,(M.evalFrom_of_append s u v).symm.trans he⟩⟩
    · rintro ⟨q,_,⟨hu,hq⟩,_,⟨hv,ht⟩,rfl⟩
      exact ⟨Language.append_mem_mul hu hv,by rw [DFA.evalFrom_of_append,hq,ht]⟩
  rw [he]
  exact AtMost.iSup fun q => (hx s hs q).mul (hy q q.property t)

theorem Known.diff (hx : Known M X V) (hy : AtMost 0 Y) : Known M (X-Y) V := by
  intro s hs t
  have he : run M (X-Y) s t = run M X s t ⊓ Yᶜ := by
    apply Language.ext
    intro w
    exact and_right_comm
  rw [he]
  exact (hx s hs t).inf hy.compl

private def piece (M : DFA α Q) (X : Language α) (V : Set Q) (a : List α) : Language α :=
  {w | w ∈ X ∧ ∀ s ∈ V, M.evalFrom s w = M.evalFrom s a}

private theorem piece_sf [Finite Q] (h : Known M X V) (hx : AtMost 0 X) (a : List α) :
    AtMost 0 (piece M X V a) := by
  have he : piece M X V a = X ⊓ (⨆ s : V, (run M X s (M.evalFrom s a))ᶜ)ᶜ := by
    apply Language.ext
    intro w
    change (w ∈ X ∧ ∀ s ∈ V, M.evalFrom s w = M.evalFrom s a) ↔
      w ∈ X ∧ w ∉ ⨆ s : V, (run M X s (M.evalFrom s a))ᶜ
    rw [Language.mem_iSup]
    constructor
    · rintro ⟨hw,hh⟩
      exact ⟨hw,fun ⟨s,hs⟩ => hs ⟨hw,hh s s.property⟩⟩
    · rintro ⟨hw,hh⟩
      exact ⟨hw,fun s hs => by_contra fun hn => hh ⟨⟨s,hs⟩,fun h => hn h.2⟩⟩
  rw [he]
  exact hx.inf (AtMost.iSup fun s : V => (h s s.property _).compl).compl

private theorem piece_known (a : List α) (hsf : AtMost 0 (piece M X V a)) :
    Known M (piece M X V a) V := by
  intro s hs t
  by_cases h : M.evalFrom s a = t
  · have he : run M (piece M X V a) s t = piece M X V a := by
      apply Language.ext
      intro w
      exact ⟨And.left,fun hw => ⟨hw,(hw.2 s hs).trans h⟩⟩
    rw [he]
    exact hsf
  · have he : run M (piece M X V a) s t = 0 := by
      apply Language.ext
      intro w
      exact ⟨fun hw => (h ((hw.1.2 s hs).symm.trans hw.2)).elim,False.elim⟩
    rw [he]
    exact .zero

private theorem fixed (h : ∀ w ∈ X, ∀ q ∈ V, M.evalFrom q w = q) (hx : AtMost 0 X∗) :
    Known M X∗ V := by
  intro s hs t
  have hf : ∀ w ∈ X∗, M.evalFrom s w = s := by
    rintro _ ⟨l,rfl,hl⟩
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatten_cons,DFA.evalFrom_of_append,h a (hl a (by simp)) s hs]
      exact ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
  by_cases e : s = t
  · have he : run M X∗ s t = X∗ := by
      apply Language.ext
      intro w
      exact ⟨And.left,fun hw => ⟨hw,(hf w hw).trans e⟩⟩
    rw [he]
    exact hx
  · have he : run M X∗ s t = 0 := by
      apply Language.ext
      intro w
      exact ⟨fun hw => (e ((hf w hw.1).symm.trans hw.2)).elim,False.elim⟩
    rw [he]
    exact .zero

private theorem proper_image (hm : Aperiodic M) (hr : Sends M X V V)
    {a : List α} (ha : a ∈ X) {q} (hq : q ∈ V) (hne : M.evalFrom q a ≠ q) :
    δ M a '' V ⊂ V := by
  refine ⟨Set.mapsTo_iff_image_subset.mp (hr a ha),fun hh => ?_⟩
  have hs : Set.SurjOn (δ M a) V V := hh
  obtain ⟨n,hn⟩ := hm a
  obtain ⟨x,_,hx⟩ := hs.iterate n hq
  change (δ M a)^[n+1] = (δ M a)^[n] at hn
  apply hne
  change δ M a q = q
  rw [← hx,← Function.iterate_succ_apply' (δ M a) n x,hn]

private theorem smaller {a : List α} (ha : a ∈ X) :
    δ M '' (↑(X - piece M X V a) : Set (List α)) ⊂ δ M '' (X : Set (List α)) := by
  refine ⟨Set.image_mono (fun _ he => he.1),fun h => ?_⟩
  obtain ⟨w,hw,he⟩ := h ⟨a,ha,rfl⟩
  exact hw.2 ⟨hw.1,fun s _ => congrFun he s⟩

private theorem close [Finite Q] (hm : Aperiodic M) (X : Language α) (V : Set Q)
    (hc : IsPrefixCode X) (hx : AtMost 0 X) (hd : AtMost 0 X∗)
    (hr : Sends M X V V) (hk : Known M X V) : Known M X∗ V := by
  classical
  by_cases hf : ∀ w ∈ X, ∀ q ∈ V, M.evalFrom q w = q
  · exact fixed hf hd
  push Not at hf
  obtain ⟨a,ha,q,hq,hne⟩ := hf
  let B := piece M X V a
  let U := X-B
  let Y := U∗ * B
  let W := δ M a '' V
  have hb : B ≤ X := fun _ h => h.1
  have hu : U ≤ X := fun _ h => h.1
  have sf : AtMost 0 B := piece_sf hk hx a
  have su : AtMost 0 U∗ := starFree_difference hc hb hd sf
  have ru : Sends M U V V := fun w h => hr w (hu h)
  have ku := close hm U V (hc.subset hu) (hx.inf sf.compl) su ru (hk.diff sf)
  have rb : Sends M B V W := by
    intro w h x hxx
    exact ⟨x,hxx,(h.2 x hxx).symm⟩
  have ry : Sends M Y V W := ru.star.comp rb
  have ky : Known M Y V := ku.mul (piece_known a sf) ru.star
  have hw : W ⊂ V := proper_image hm hr ha hq hne
  have ry' : Sends M Y W W := fun w h _ hs => ry w h (hw.1 hs)
  have sy : AtMost 0 Y∗ := by
    rw [show Y∗ = 1 + X∗ * B from returns_star hb]
    exact .add .one (hd.mul sf)
  have ks := close hm Y W (hc.returns hb) (su.mul sf) sy ry' (fun s hs => ky s (hw.1 hs))
  have hsplit : X∗ = U∗ + Y * Y∗ * U∗ := by
    have he := star_union U B
    rw [show U + B = X from union_diff hb] at he
    change X∗ = Y∗ * U∗ at he
    rw [he,← Language.one_add_self_mul_kstar_eq_kstar Y,add_mul,one_mul]
    simp only [Language.one_add_self_mul_kstar_eq_kstar]
  rw [hsplit]
  exact ku.add ((ky.mul ks ry).mul ku
    (fun w h x hs => hw.1 ((ry.comp ry'.star) w h hs)))
termination_by (V.ncard, (δ M '' (X : Set (List α))).ncard)
decreasing_by
  · exact Prod.Lex.right _ (Set.ncard_lt_ncard (smaller (M := M) (V := V) ha))
  · exact Prod.Lex.left _ _ (Set.ncard_lt_ncard hw)

theorem starFree [Finite α] [Finite Q] (hm : Aperiodic M) : AtMost 0 M.accepts := by
  let X : Language α := Set.range (fun a : α => [a])
  have hc : IsPrefixCode X := by
    constructor
    · rintro ⟨_,h⟩
      contradiction
    · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ h
      exact h.eq_of_length (by simp)
  have hx : Set.Finite (X : Set (List α)) := Set.finite_range _
  have he : X∗ = ⊤ := by
    apply Language.ext
    intro w
    refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
    induction w with
    | nil => exact Language.nil_mem_kstar _
    | cons a w ih => exact mem_star_append (mem_star_single (show [a] ∈ X from ⟨a,rfl⟩)) (ih (Set.mem_univ _))
  have ht : AtMost 0 X∗ := by
    rw [he]
    simpa using (AtMost.compl (show AtMost 0 (⊥ : Language α) from .zero))
  have hk : Known M X Set.univ := fun _ _ _ => .finite (hx.subset fun _ h => h.1)
  have hg := close hm X Set.univ hc (.finite hx) ht (fun _ _ _ _ => Set.mem_univ _) hk
  have ee : M.accepts = ⨆ t : M.accept, run M X∗ M.start t := by
    apply Language.ext
    intro w
    rw [DFA.mem_accepts,Language.mem_iSup]
    exact ⟨fun hw => ⟨⟨M.eval w,hw⟩,he.symm ▸ (show w ∈ (⊤ : Language α) from Set.mem_univ _),rfl⟩,
      fun ⟨t,_,h⟩ => (show M.eval w = t from h).symm ▸ t.property⟩
  rw [ee]
  exact AtMost.iSup fun t => hg _ (Set.mem_univ _) t

end Aperiodic
end StarHeight
