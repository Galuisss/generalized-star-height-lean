module

public import StarHeight.EarlyMatch
public import StarHeight.Frame
public import StarHeight.Bridges

/-! Corrections are chosen before testing a sending certificate. The two
off-origin rules have the same algebraic form after applying the common tail. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Scheme

open EpisodeCompetition EpisodeTerminal EarlyEnds EarlyState EpisodeTuple
open OAI.GeneralizedStarHeight WordIntervals SplitMetadata ObservedInner
open scoped Classical

variable {α W M : Type*} [AddCommGroup W] [Fintype M] {g K r : ℕ}
  (S : Scheme α M g K r) (A : Parameters α W) (f : ℤ → α)
  (middle : ℤ → Prop) (F : ℤ → Frame M)
  (β : Shift M (Space M) (ZMod 2) g)

noncomputable def input (p : ℤ) : Space M :=
  if h : p ∈ S.positions then (S.label p h).2.1.input else 0

noncomputable def output (p : ℤ) : Space M :=
  if h : p ∈ S.positions then (S.label p h).2.1.output else 0

theorem input_eq {p : ℤ} {a : Key M g} (h : S.hasKey a p) : S.input p = a.input := by
  obtain ⟨hp,ha⟩ := h
  rw [input,dite_eq_left hp,ha]

theorem output_eq {p : ℤ} {a : Key M g} (h : S.hasKey a p) : S.output p = a.output := by
  obtain ⟨hp,ha⟩ := h
  rw [output,dite_eq_left hp,ha]

def potential (s k t : ℤ) : Prop :=
  k-s ∈ S.positions ∧ S.accepts A f k t ∧ ¬middle t

noncomputable def target (s : ℤ) : Option (ℤ × ℤ) :=
  match S.contact A f s with
  | some pair => some pair
  | none =>
    if h : ∃ p : ℤ × ℤ, S.potential A f middle s p.1 p.2 then some h.choose else none

theorem target_eq {s k t : ℤ} (hs : ¬ S.eligible A f s)
    (hp : S.potential A f middle s k t) : S.target A f middle s = some (k,t) := by
  rw [target]
  cases hc : S.contact A f s with
  | some q =>
    obtain ⟨hk,ht⟩ := S.contact_pair A f hp.2.1 hp.1 hs hc
    rw [hk,ht]
  | none =>
    have he : ∃ p : ℤ × ℤ, S.potential A f middle s p.1 p.2 := ⟨(k,t),hp⟩
    obtain ⟨hq,h,h'⟩ := he.choose_spec
    have hh := S.no_contact_unique A f h hq hp.2.1 hp.1 hs hc
    simp only [dite_eq_left he]
    exact congrArg some (Prod.ext hh.1 hh.2 : he.choose = (k,t))

noncomputable def correction [Monoid M] (s : ℤ) (d : Fin g → M) : Space M :=
  if S.eligible A f s then
    if middle s then 0 else (F s).tail (β (F s).psi d)
  else
    match S.target A f middle s with
    | some (k,t) => (F t).tail (S.output (k-t)) - (F s).apply (List.ofFn d).prod (S.input (k-s))
    | none => 0

variable [Monoid M]

theorem competing_update {s k t : ℤ} (hs : ¬ S.eligible A f s)
    (hp : S.potential A f middle s k t) (d : Fin g → M) :
    (F s).apply (List.ofFn d).prod (S.input (k-s)) + S.correction A f middle F β s d =
      (F t).tail (S.output (k-t)) := by
  rw [correction,ite_eq_right hs,S.target_eq A f middle hs hp]
  exact EarlyState.competing ((F s).tail.comp ((F s).psi _)) _ _

theorem contact_correction {s k t : ℤ} (hs : ¬ S.eligible A f s)
    (hc : S.contact A f s = some (k,t)) (ht : (F s).tail = (F t).tail) (d : Fin g → M) :
    S.correction A f middle F β s d =
      (F t).tail (S.output (k-t) - (F s).psi (List.ofFn d).prod (S.input (k-s))) := by
  simp only [correction,ite_eq_right hs,target,hc,Frame.apply,ht,map_sub]

theorem zero_correction {s : ℤ} (hs : ¬ S.eligible A f s)
    (hc : S.contact A f s = none) (hn : ∀ k t, ¬ S.potential A f middle s k t)
    (d : Fin g → M) : S.correction A f middle F β s d = 0 := by
  have hh : ¬ ∃ p : ℤ × ℤ, S.potential A f middle s p.1 p.2 := fun ⟨p,hp⟩ => hn _ _ hp
  simp only [correction,ite_eq_right hs,target,hc,dite_eq_right hh]

variable (T : FreeMonoid α →* M) (b : Fin (g+1) → ℤ)

/-- A certificate at the sending cut constrains every possible product in
the omitted interval, including the one stretched across padding. -/
theorem pair_update {s k t len : ℤ} {a a' : Key M g}
    (ha : S.hasKey a (k-(s+len))) (ha' : S.hasKey a' (k-t))
    (hp : S.potential A f middle (s+len) k t)
    (hpre : Prefix T β a f (fun i => s+b i))
    (hsuf : Suffix T a' f (fun i => t+b i) (F t).psi) :
    let d := extendedTuple T f b s len a.j
    (F (s+len)).apply (List.ofFn d).prod a.input +
      S.correction A f middle F β (s+len) d = (F t).tail a'.output := by
  dsimp only
  by_cases hs : S.eligible A f (s+len)
  · obtain rfl := S.true_origin A f hp.2.1 hp.1 hs
    have heq : a = a' := by
      obtain ⟨_,ha⟩ := ha
      obtain ⟨_,ha'⟩ := ha'
      exact ha.symm.trans ha'
    subst a'
    rw [correction,ite_eq_left hs,ite_eq_right hp.2.2,Frame.apply,← map_add]
    apply congrArg
    exact pair_sound T β (extend_prefix T β a f b s len hpre)
      (extend_suffix T a f b s len (F (s+len)).psi hsuf)
  · have h := S.competing_update A f middle F β hs hp (extendedTuple T f b s len a.j)
    rwa [S.input_eq ha,S.output_eq ha'] at h

theorem cover_update {s : ℤ} (hs : S.eligible A f s) (hm : ¬middle s)
    (hcount : (S.rivals A f s).card ≤ K)
    (hw : A.headFault f s → ∃ i, (S.band i).Hit f s)
    (hgap : ∀ i, 5*S.H+1 < (S.band i).d)
    (hW : (A.searches.B - 1) * A.searches.S ≤ 2 * A.searches.d)
    (hover : (A.searches.d:ℤ)^2 + S.H ≤ A.searches.K)
    (reject : ℤ → Prop)
    (hreject : ∀ a Q, (∀ p ∈ Q, S.hasKey a p) → (Finset.filter reject Q).card ≤ K)
    (x : Space M) (hβ : ∀ ψ, ShiftTableProperty g (table ψ) (β ψ)) :
    let d := fun i : Fin g => product T f (s+b i.castSucc) (s+b i.succ)
    ∃ p a, S.hasKey a p ∧ ¬reject p ∧ S.potential A f middle s (s+p) s ∧ a.input = x ∧
      Prefix T β a f (fun i => s+b i) ∧ Suffix T a f (fun i => s+b i) (F s).psi ∧
      (F s).apply (List.ofFn d).prod x + S.correction A f middle F β s d = (F s).tail a.output := by
  obtain ⟨a,hi,hpre,hsuf,ho⟩ := available T β f (fun i => s+b i) (F s).psi x (hβ _)
  obtain ⟨p,ha,hr,hp⟩ := S.cover A f s a reject hs hcount hw hgap hW hover (hreject a)
  refine ⟨p,a,ha,hr,⟨by rw [add_sub_cancel_left];exact ha.choose, hp,hm⟩,hi,hpre,hsuf,?_⟩
  rw [correction,ite_eq_left hs,ite_eq_right hm,Frame.apply,← map_add,ho]
  rfl

end StarHeight.EarlyPlan.Scheme
