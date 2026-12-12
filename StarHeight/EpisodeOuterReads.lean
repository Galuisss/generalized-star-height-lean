module

public import StarHeight.EpisodeOuter
public import StarHeight.EpisodeTerminal
public import OAI.Computability.StarHeight.BoundarySnapshots

@[expose] public section

namespace StarHeight
namespace EpisodeOuter

open OAI.GeneralizedStarHeight RightRegular WordIntervals
open scoped Classical

variable {α M : Type*} [Monoid M] [Fintype M]

inductive Role (g : ℕ)
  | left
  | extra
  | ordinary (search : Fin (g+1))
  | main (coordinate : Fin g)
  deriving DecidableEq, Fintype

structure Tag (M : Type*) [Monoid M] [Fintype M] (g B : ℕ) where
  role : Role g
  referenceLeft : Bool
  index : Fin B
  input : V M
  output : V M
  intermediary : V M
  leftProduct : M
  rightProduct : M
  entries : Fin g → Entry M

noncomputable instance {g B : ℕ} : Fintype (Tag M g B) := by
  classical
  exact Fintype.ofEquiv
    (Role g × Bool × Fin B × V M × V M × V M × M × M × (Fin g → Entry M))
    { toFun := fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2.1,
        p.2.2.2.2.2.2.1,p.2.2.2.2.2.2.2.1,p.2.2.2.2.2.2.2.2⟩
      invFun := fun t => (t.role,t.referenceLeft,t.index,t.input,t.output,t.intermediary,
        t.leftProduct,t.rightProduct,t.entries)
      left_inv := by rintro ⟨_,_,_,_,_,_,_,_,_⟩; rfl
      right_inv := by intro t; cases t; rfl }

structure Plan (α M : Type*) (g B : ℕ) where
  earlyEnd : ℤ
  lag : ℤ
  references : (ℤ → α) → EpisodeLocal.References
  ordinary : (ℤ → α) → Fin (g+1) → EpisodeLocal.Window
  extra : (ℤ → α) → EpisodeLocal.Window
  offsets : Role g → Fin B → Finset ℤ
  forward : (ℤ → α) → ℤ → M
  backward : (ℤ → α) → ℤ → M
  prediction : (ℤ → α) → ℤ → Fin g → M

variable {W : Type*} [AddCommGroup W] {g B : ℕ}

noncomputable def outerSearch (W : EpisodeLocal.Window) (t u : ℤ) : Option ℤ :=
  MarkerSearch.search W.markers (t + W.center + W.left u) (t + W.center + W.right u)

noncomputable def Plan.allOffsets (A : Plan α M g B) : Finset ℤ :=
  Finset.univ.biUnion fun p : Role g × Fin B => A.offsets p.1 p.2

def Plan.hypothesis (A : Plan α M g B) (k a : ℤ) : ℤ := k - A.lag - a

def Plan.referenceOrigin (A : Plan α M g B) (s : ℤ) : ℤ := s + A.lag

noncomputable def Plan.index (A : Plan α M g B) (f : ℤ → α) (s : ℤ) : ℤ :=
  let t := A.referenceOrigin s
  ((A.references f).select B t).elim 0 fun m => (m-t)%B

noncomputable def Plan.mainAnchors (A : Plan α M g B) (f : ℤ → α) (s : ℤ) : Option (Fin (g+1) → ℤ) :=
  let t := A.referenceOrigin s
  let u := A.index f s
  if (A.references f).right B t = none ∨
      ((A.references f).left t ≠ none ∧ outerSearch (A.extra f) t u = none) then none
  else if h : ∀ j, ∃ q, outerSearch (A.ordinary f j) t u = some q then
    some (fun j => (h j).choose)
  else none

omit [Monoid M] [Fintype M] in
theorem Plan.mainAnchors_spec (A : Plan α M g B) (f : ℤ → α) (s : ℤ) (a : Fin (g+1) → ℤ) :
    A.mainAnchors f s = some a ↔
      (A.references f).right B (A.referenceOrigin s) ≠ none ∧
      ((A.references f).left (A.referenceOrigin s) ≠ none →
        outerSearch (A.extra f) (A.referenceOrigin s) (A.index f s) ≠ none) ∧
      ∀ j, outerSearch (A.ordinary f j) (A.referenceOrigin s) (A.index f s) = some (a j) := by
  classical
  unfold Plan.mainAnchors
  dsimp only
  split_ifs with h h'
  · simp only [false_iff]
    intro hh
    exact h.elim hh.1 (fun ⟨h₁,h₂⟩ => hh.2.1 h₁ h₂)
  · constructor
    · intro he
      have hh := Option.some.inj he
      refine ⟨fun hn => h (Or.inl hn), fun h₁ h₂ => h (Or.inr ⟨h₁,h₂⟩), ?_⟩
      intro j
      have he' := (h' j).choose_spec
      rwa [congrFun hh j] at he'
    · rintro ⟨_,_,ha⟩
      congr 1
      funext j
      exact Option.some.inj ((h' j).choose_spec.symm.trans (ha j))
  · simp only [false_iff]
    intro hh
    exact h' (fun j => ⟨a j, hh.2.2 j⟩)

def Plan.receiverGuard (A : Plan α M g B) (E : EpisodeTerminal.Parameters α W)
    (f : ℤ → α) (k b Q : ℤ) : Prop :=
  ∀ a ∈ A.allOffsets, E.regularRead f (A.hypothesis k a) = some (Q,b)

omit [Monoid M] [Fintype M] in
theorem Plan.true_regular (A : Plan α M g B) (E : EpisodeTerminal.Parameters α W)
    {f : ℤ → α} {s k b Q a : ℤ} {role : Role g} {idx : Fin B}
    (hslot : a ∈ A.offsets role idx) (hk : k = A.referenceOrigin s + a)
    (hguard : A.receiverGuard E f k b Q) :
    E.regularRead f s = some (Q,b) := by
  have h := hguard a (Finset.mem_biUnion.mpr ⟨(role, idx), Finset.mem_univ _, hslot⟩)
  have he : A.hypothesis k a = s := by dsimp [Plan.hypothesis, Plan.referenceOrigin] at *; omega
  rwa [he] at h

def Plan.leftReferenceOK (A : Plan α M g B) (f : ℤ → α) (s : ℤ) (tag : Tag M g B) : Prop :=
  let t := A.referenceOrigin s
  if tag.referenceLeft then
    ∃ m, (A.references f).left t = some m ∧ (m-t)%B = tag.index.val
  else (A.references f).left t = none

def Plan.rightReferenceOK (A : Plan α M g B) (f : ℤ → α) (k : ℤ) (tag : Tag M g B) : Prop :=
  if tag.referenceLeft then True else ∃ m, (m-k)%B = tag.index.val ∧
    ∀ a ∈ A.offsets tag.role tag.index, (A.references f).right B (k-a) = some m

theorem Plan.index_of_references (A : Plan α M g B) (f : ℤ → α) {s k a : ℤ} {tag : Tag M g B}
    (hpos : a ∈ A.offsets tag.role tag.index) (hk : k = A.referenceOrigin s + a) (hB : (B : ℤ) ∣ a)
    (hL : A.leftReferenceOK f s tag) (hR : A.rightReferenceOK f k tag) :
    A.index f s = tag.index.val := by
  let t := A.referenceOrigin s
  cases h : tag.referenceLeft
  · obtain ⟨m, hm, hright⟩ : ∃ m, (m-k)%B = tag.index.val ∧
        ∀ a ∈ A.offsets tag.role tag.index, (A.references f).right B (k-a) = some m := by
      simpa [Plan.rightReferenceOK, h] using hR
    have hleft : (A.references f).left t = none := by simpa [Plan.leftReferenceOK, h, t] using hL
    have he : k-a=t := by omega
    have hright' := hright a hpos
    rw [he] at hright'
    have hmod : (m-t) % B = (m-k) % B := by
      apply Int.modEq_iff_dvd.mpr
      have he' : (m-k)-(m-t) = -a := by omega
      rw [he']
      exact dvd_neg.mpr hB
    change ((A.references f).select B t).elim 0 (fun m => (m-t)%B) = tag.index.val
    simp only [EpisodeLocal.References.select, hleft, hright', Option.elim_some]
    exact hmod.trans hm
  · obtain ⟨m, hleft, hm⟩ : ∃ m, (A.references f).left t = some m ∧ (m-t)%B = tag.index.val := by
      simpa [Plan.leftReferenceOK, h, t] using hL
    change ((A.references f).select B t).elim 0 (fun m => (m-t)%B) = tag.index.val
    simp only [EpisodeLocal.References.select, hleft, Option.elim_some]
    exact hm


variable [NeZero g]

def Plan.products (A : Plan α M g B) (T : FreeMonoid α →* M)
    (f : ℤ → α) (s d : ℤ) (a : Fin (g+1) → ℤ) : SearchProducts M g where
  head := A.backward f s * product T f (s+A.earlyEnd) (a 0)
  entries := predictedCell (fun i => product T f (a i.castSucc) (a i.succ)) (A.prediction f s)
  tail := product T f (a (Fin.last g)) d

omit [Fintype M] in
theorem products_actual_mul {d p : Fin g → M} :
    actualProduct (predictedCell d p) = (List.ofFn d).prod := rfl

noncomputable def Plan.snapshot (A : Plan α M g B) (T : FreeMonoid α →* M)
    (f : ℤ → α) (s d b : ℤ)
    (hpatch : A.forward f s * A.backward f s * product T f (s+A.earlyEnd) d =
      product T f (s+A.earlyEnd) d)
    (horders : ∀ a, A.mainAnchors f s = some a →
      Monotone a ∧ s+A.earlyEnd ≤ a 0 ∧ a (Fin.last g) ≤ d) : Snapshot M g where
  before := product T f s (s+A.earlyEnd)
  forwardPatch := A.forward f s
  backwardPatch := A.backward f s
  middle := product T f (s+A.earlyEnd) d
  after := product T f d b
  search := (A.mainAnchors f s).map (A.products T f s d)
  patch := hpatch
  factor F eq := by
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨hm, hL, hR⟩ := horders a ha
    rw [product_chain_with_ends T f a hm hL hR]
    dsimp only [Plan.products]
    rw [products_actual_mul]
    simp only [mul_assoc]

structure Plan.MainSend (A : Plan α M g B) (T : FreeMonoid α →* M)
    (β : (Fin g → Entry M) → V M) (f : ℤ → α) (s : ℤ) (tag : Tag M g B) (j : Fin g) where
  anchors : Fin (g+1) → ℤ
  read : ∀ i, i.val ≤ j.val →
    outerSearch (A.ordinary f i) (A.referenceOrigin s) tag.index.val = some (anchors i)
  left : tag.leftProduct = A.backward f s * product T f (s+A.earlyEnd) (anchors 0)
  actual : ∀ i < j, (tag.entries i).1 = product T f (anchors i.castSucc) (anchors i.succ)
  prediction : ∀ i ≠ j, (tag.entries i).2 = (predictedCell (fun _ => (1:M)) (A.prediction f s) i).2
  certificate : ∀ m, action M (actualProduct (Function.update tag.entries j m))
    (action M tag.leftProduct tag.input) + β (Function.update tag.entries j m) = tag.intermediary
  output : tag.output = action M tag.rightProduct tag.intermediary

structure Plan.MainReceive (A : Plan α M g B) (T : FreeMonoid α →* M)
    (f : ℤ → α) (k d : ℤ) (tag : Tag M g B) (j : Fin g) where
  anchors : Fin (g+1) → ℤ
  read : ∀ a ∈ A.offsets tag.role tag.index, ∀ i, j.val < i.val →
    outerSearch (A.ordinary f i) (k-a) tag.index.val = some (anchors i)
  right : tag.rightProduct = product T f (anchors (Fin.last g)) d
  actual : ∀ i, j < i → (tag.entries i).1 = product T f (anchors i.castSucc) (anchors i.succ)
  extra_present : tag.referenceLeft = true → ∀ a ∈ A.offsets tag.role tag.index,
    outerSearch (A.extra f) (k-a) tag.index.val ≠ none

def Plan.PeriodicInput (A : Plan α M g B) (T : FreeMonoid α →* M)
    (f : ℤ → α) (s k : ℤ) (tag : Tag M g B) : Prop :=
  tag.leftProduct = A.backward f s * product T f (s+A.earlyEnd) k

def Plan.PeriodicOutput (T : FreeMonoid α →* M)
    (f : ℤ → α) (k d : ℤ) (tag : Tag M g B) : Prop :=
  tag.output = action M (product T f k d) (action M tag.leftProduct tag.input)

def Plan.SendRole (A : Plan α M g B) (T : FreeMonoid α →* M)
    (β : (Fin g → Entry M) → V M) (f : ℤ → α) (s k : ℤ) (tag : Tag M g B) : Prop :=
  let t := A.referenceOrigin s
  match tag.role with
  | .left => A.PeriodicInput T f s k tag
  | .extra =>
    tag.referenceLeft = true ∧ A.leftReferenceOK f s tag ∧
      outerSearch (A.extra f) t tag.index.val = none ∧ A.PeriodicInput T f s k tag
  | .ordinary i =>
    A.leftReferenceOK f s tag ∧ outerSearch (A.ordinary f i) t tag.index.val = none ∧
      A.PeriodicInput T f s k tag
  | .main j => A.leftReferenceOK f s tag ∧ Nonempty (A.MainSend T β f s tag j)

def Plan.ReceiveRole (A : Plan α M g B) (T : FreeMonoid α →* M)
    (f : ℤ → α) (k d : ℤ) (tag : Tag M g B) : Prop :=
  match tag.role with
  | .left => (∀ a ∈ A.offsets tag.role tag.index, (A.references f).right B (k-a) = none) ∧
    Plan.PeriodicOutput T f k d tag
  | .extra => Plan.PeriodicOutput T f k d tag
  | .ordinary _ => A.rightReferenceOK f k tag ∧ Plan.PeriodicOutput T f k d tag
  | .main j => A.rightReferenceOK f k tag ∧ Nonempty (A.MainReceive T f k d tag j)

theorem Plan.periodic_result (A : Plan α M g B) (T : FreeMonoid α →* M)
    (β : (Fin g → Entry M) → V M) {f : ℤ → α} {s k d b : ℤ}
    {tag : Tag M g B} {x : V M} (hpre : s + A.earlyEnd ≤ k) (hpost : k ≤ d)
    (hpatch : A.forward f s * A.backward f s * product T f (s+A.earlyEnd) d =
      product T f (s+A.earlyEnd) d)
    (horder : ∀ a, A.mainAnchors f s = some a → Monotone a ∧ s+A.earlyEnd ≤ a 0 ∧ a (Fin.last g) ≤ d)
    (hX : tag.input = inputField (A.snapshot T f s d b hpatch horder) x)
    (he : A.mainAnchors f s = none)
    (hS : A.PeriodicInput T f s k tag) (hR : Plan.PeriodicOutput T f k d tag) :
    update (A.snapshot T f s d b hpatch horder) β none x =
      action M (product T f d b) tag.output := by
  apply transmit_periodic _ β (leftProduct := tag.leftProduct) (rightProduct := product T f k d)
  · simp [Plan.snapshot, he]
  · exact hX
  · change tag.leftProduct * product T f k d = A.backward f s * product T f (s+A.earlyEnd) d
    rw [hS, mul_assoc, ← product_append T f hpre hpost]
  · exact hR


set_option maxHeartbeats 800000 in
theorem Plan.diagonal_result (A : Plan α M g B) (T : FreeMonoid α →* M)
    (β : (Fin g → Entry M) → V M) {f : ℤ → α} {s k d b a : ℤ}
    {tag : Tag M g B} {x : V M} (hpre : s + A.earlyEnd ≤ k) (hpost : k ≤ d)
    (hpatch : A.forward f s * A.backward f s * product T f (s+A.earlyEnd) d =
      product T f (s+A.earlyEnd) d)
    (horder : ∀ a, A.mainAnchors f s = some a → Monotone a ∧ s+A.earlyEnd ≤ a 0 ∧ a (Fin.last g) ≤ d)
    (hX : tag.input = inputField (A.snapshot T f s d b hpatch horder) x)
    (hpos : a ∈ A.offsets tag.role tag.index) (hk : k = A.referenceOrigin s + a) (hB : (B : ℤ) ∣ a)
    (hextra : ∀ u : Fin B, (A.references f).right B (A.referenceOrigin s) = none →
      outerSearch (A.extra f) (A.referenceOrigin s) u.val = none)
    (hS : A.SendRole T β f s k tag) (hR : A.ReceiveRole T f k d tag) :
    update (A.snapshot T f s d b hpatch horder) β none x =
      action M (product T f d b) tag.output := by
  let t := A.referenceOrigin s
  have hka : k-a = t := by omega
  have per (h : A.mainAnchors f s = none) (hs : A.PeriodicInput T f s k tag)
      (hr : Plan.PeriodicOutput T f k d tag) :=
    A.periodic_result T β hpre hpost hpatch horder hX h hs hr
  cases hrole : tag.role with
  | left =>
    simp only [Plan.SendRole, Plan.ReceiveRole, hrole] at hS hR
    have h := hR.1 a (hrole ▸ hpos)
    rw [hka] at h
    exact per (by change (A.references f).right B (A.referenceOrigin s) = none at h; simp [Plan.mainAnchors, h]) hS hR.2
  | extra =>
    simp only [Plan.SendRole, Plan.ReceiveRole, hrole] at hS hR
    obtain ⟨hleft, hL, hz, hP⟩ := hS
    have hRightOK : A.rightReferenceOK f k tag := by simp [Plan.rightReferenceOK, hleft]
    have hi := A.index_of_references f hpos hk hB hL hRightOK
    have hL' : (A.references f).left t ≠ none := by
      obtain ⟨m, hm, _⟩ :
          ∃ m, (A.references f).left t = some m ∧ (m-t)%B = tag.index.val := by
        simpa [Plan.leftReferenceOK, hleft, t] using hL
      rw [hm]
      simp
    have he : outerSearch (A.extra f) t (A.index f s) = none := hi ▸ hz
    have hs : A.mainAnchors f s = none := by
      change (A.references f).left (A.referenceOrigin s) ≠ none at hL'
      change outerSearch (A.extra f) (A.referenceOrigin s) (A.index f s) = none at he
      simp [Plan.mainAnchors, hL', he]
    exact per hs hP hR
  | ordinary i =>
    simp only [Plan.SendRole, Plan.ReceiveRole, hrole] at hS hR
    obtain ⟨hL, hz, hs⟩ := hS
    have hi := A.index_of_references f hpos hk hB hL hR.1
    have he : outerSearch (A.ordinary f i) t (A.index f s) = none := hi ▸ hz
    have hc : A.mainAnchors f s = none := by
      cases hh : A.mainAnchors f s with
      | none => rfl
      | some a =>
        have ho := ((A.mainAnchors_spec f s a).mp hh).2.2 i
        rw [he] at ho
        cases ho
    exact per hc hs hR.2
  | main j =>
    simp only [Plan.SendRole, Plan.ReceiveRole, hrole] at hS hR
    obtain ⟨hL, ⟨send⟩⟩ := hS
    obtain ⟨hR, ⟨recv⟩⟩ := hR
    have hi := A.index_of_references f hpos hk hB hL hR
    let a' (i : Fin (g+1)) := if i.val ≤ j.val then send.anchors i else recv.anchors i
    have hread (i : Fin (g+1)) : outerSearch (A.ordinary f i) t (A.index f s) = some (a' i) := by
      rw [hi]
      by_cases h : i.val ≤ j.val
      · simpa [a', h] using send.read i h
      · have hh := recv.read a hpos i (lt_of_not_ge h)
        rw [hka] at hh
        simpa [a', h] using hh
    have hExtra : (A.references f).left t ≠ none →
        outerSearch (A.extra f) t (A.index f s) ≠ none := by
      intro hn
      rw [hi]
      have hp : tag.referenceLeft = true := by
        cases h : tag.referenceLeft
        · exact (hn (by simpa [Plan.leftReferenceOK, h, t] using hL)).elim
        · rfl
      have hh := recv.extra_present hp a hpos
      rwa [hka] at hh
    have hRight : (A.references f).right B t ≠ none := by
      cases h : tag.referenceLeft
      · obtain ⟨m, _, hm⟩ : ∃ m, (m-k)%B = tag.index.val ∧
            ∀ a ∈ A.offsets tag.role tag.index, (A.references f).right B (k-a) = some m := by
          simpa [Plan.rightReferenceOK, h] using hR
        have he := hm a hpos
        rw [hka] at he
        rw [he]
        simp
      · have he := recv.extra_present h a hpos
        rw [hka] at he
        exact fun hn => he (hextra tag.index hn)
    have ha := (A.mainAnchors_spec f s a').mpr ⟨hRight, hExtra, hread⟩
    let F := A.products T f s d a'
    have hF : (A.snapshot T f s d b hpatch horder).search = some F := by
      simp [Plan.snapshot, ha, F]
    have hA : a' 0 = send.anchors 0 := by simp [a']
    have hC : a' (Fin.last g) = recv.anchors (Fin.last g) := by
      have hh : ¬ g ≤ j.val := not_le.mpr j.isLt
      simp [a', hh]
    have hleft : tag.leftProduct = F.head := by
      simpa [F, Plan.products, hA] using send.left
    have hright : tag.rightProduct = F.tail := by
      simpa [F, Plan.products, hC] using recv.right
    have hmatch (i : Fin g) (hne : i ≠ j) : tag.entries i = F.entries i := by
      apply Prod.ext
      · rcases lt_or_gt_of_ne hne with h | h
        · have h₁ : i.val ≤ j.val := h.le
          have h₂ : i.val+1 ≤ j.val := h
          change (tag.entries i).1 = product T f (a' i.castSucc) (a' i.succ)
          rw [show a' i.castSucc = send.anchors i.castSucc from ite_eq_left h₁,
            show a' i.succ = send.anchors i.succ from ite_eq_left h₂]
          exact send.actual i h
        · have h₁ : ¬ i.val ≤ j.val := not_le.mpr h
          have h₂ : ¬ i.val+1 ≤ j.val := not_le.mpr (Nat.lt_succ_of_lt h)
          change (tag.entries i).1 = product T f (a' i.castSucc) (a' i.succ)
          rw [show a' i.castSucc = recv.anchors i.castSucc from ite_eq_right h₁,
            show a' i.succ = recv.anchors i.succ from ite_eq_right h₂]
          exact recv.actual i h
      · simpa [F, Plan.products, predictedCell] using send.prediction i hne
    apply transmit_main _ β j hF hX hmatch
    · simpa only [← hleft] using send.certificate
    · simpa only [← hright] using send.output


structure ClockTests (τ W : Type*) [AddCommGroup W] where
  send : τ → Set W
  receive : τ → Set W
  graph : ∀ z,
    (∀ a b, (∃ i ∈ send a, ∃ j ∈ receive b, i + j = z) → a = b) ∨
      ∃ a b, a ≠ b ∧ (∃ i ∈ send a, ∃ j ∈ receive b, i + j = z) ∧
        ∀ c d, (∃ i ∈ send c, ∃ j ∈ receive d, i + j = z) → c = a ∧ d = b

def ClockTests.Edge {τ : Type*} (C : ClockTests τ W) (z : W) (a b : τ) : Prop :=
  ∃ i ∈ C.send a, ∃ j ∈ C.receive b, i + j = z

noncomputable def ClockTests.offChoice {τ : Type*} (C : ClockTests τ W) (z : W) : Option (τ × τ) :=
  if h : ∃ ab : τ × τ, ab.1 ≠ ab.2 ∧ C.Edge z ab.1 ab.2 then some h.choose else none

theorem ClockTests.off_none {τ : Type*} (C : ClockTests τ W) {z : W} {a b : τ}
    (h : C.offChoice z = none) (he : C.Edge z a b) : a = b := by
  by_contra hn
  have hex : ∃ ab : τ × τ, ab.1 ≠ ab.2 ∧ C.Edge z ab.1 ab.2 := ⟨(a,b),hn,he⟩
  simp [ClockTests.offChoice, hex] at h

theorem ClockTests.off_some {τ : Type*} (C : ClockTests τ W) {z : W} {a b : τ} {p : τ×τ}
    (h : C.offChoice z = some p) (he : C.Edge z a b) : p = (a,b) := by
  unfold ClockTests.offChoice at h
  split_ifs at h with h'
  have hp := h'.choose_spec
  rw [Option.some.inj h] at hp
  rcases C.graph z with hd | ⟨c,d,_,_,hu⟩
  · exact (hp.1 (hd _ _ hp.2)).elim
  · have hp' := hu _ _ hp.2
    have hab := hu _ _ he
    exact Prod.ext (hp'.1.trans hab.1.symm) (hp'.2.trans hab.2.symm)

def Plan.Send (A : Plan α M g B) (T : FreeMonoid α →* M) (C : ClockTests (Tag M g B) W)
    (φ : ℤ →+ W) (β : (Fin g → Entry M) → V M) (f : ℤ → α) (s k : ℤ)
    (x : V M) (tag : Tag M g B) : Prop :=
  (∃ a ∈ A.offsets tag.role tag.index, k = A.referenceOrigin s + a) ∧
    tag.input = action M (product T f s (s+A.earlyEnd) * A.forward f s) x ∧
    φ (k - A.referenceOrigin s) ∈ C.send tag ∧ A.SendRole T β f s k tag

def Plan.Receive (A : Plan α M g B) (T : FreeMonoid α →* M) (E : EpisodeTerminal.Parameters α W)
    (C : ClockTests (Tag M g B) W) (f : ℤ → α) (k d b Q : ℤ)
    (y : V M) (tag : Tag M g B) : Prop :=
  A.receiverGuard E f k b Q ∧ y = action M (product T f d b) tag.output ∧
    E.clock (Q-k) ∈ C.receive tag ∧ A.ReceiveRole T f k d tag

noncomputable def Plan.translated (A : Plan α M g B) (T : FreeMonoid α →* M)
    (C : ClockTests (Tag M g B) W) (φ : ℤ →+ W) (β : (Fin g → Entry M) → V M)
    (f : ℤ → α) (s d b Q : ℤ)
    (hpatch : A.forward f s * A.backward f s * product T f (s+A.earlyEnd) d =
      product T f (s+A.earlyEnd) d)
    (horder : ∀ a, A.mainAnchors f s = some a → Monotone a ∧ s+A.earlyEnd ≤ a 0 ∧ a (Fin.last g) ≤ d)
    (x : V M) : V M :=
  update (A.snapshot T f s d b hpatch horder) β
    ((C.offChoice (φ (Q - A.referenceOrigin s))).map fun p => (p.1.input,p.2.output)) x

/-- The two independent outer tests recover the regular endpoint and the assigned
affine map, including when two different tags meet at the cut. -/
theorem Plan.transmission_sound (A : Plan α M g B) (T : FreeMonoid α →* M)
    (E : EpisodeTerminal.Parameters α W) (C : ClockTests (Tag M g B) W) (β : (Fin g → Entry M) → V M)
    {f : ℤ → α} {s k d b Q : ℤ} {sender receiver : Tag M g B} {x y : V M}
    (hpre : s + A.earlyEnd ≤ k) (hpost : k ≤ d)
    (hpatch : A.forward f s * A.backward f s * product T f (s+A.earlyEnd) d =
      product T f (s+A.earlyEnd) d)
    (horder : ∀ a, A.mainAnchors f s = some a → Monotone a ∧ s+A.earlyEnd ≤ a 0 ∧ a (Fin.last g) ≤ d)
    (hmod : ∀ role idx a, a ∈ A.offsets role idx → (B : ℤ) ∣ a)
    (hextra : ∀ u : Fin B, (A.references f).right B (A.referenceOrigin s) = none →
      outerSearch (A.extra f) (A.referenceOrigin s) u.val = none)
    (hS : A.Send T C E.clock β f s k x sender) (hR : A.Receive T E C f k d b Q y receiver) :
    E.regularRead f s = some (Q,b) ∧ A.translated T C E.clock β f s d b Q hpatch horder x = y := by
  obtain ⟨⟨a, ha, hk⟩, hX, hi, hs⟩ := hS
  obtain ⟨hg, hy, hj, hr⟩ := hR
  refine ⟨A.true_regular E ha hk hg, ?_⟩
  have he : C.Edge (E.clock (Q-A.referenceOrigin s)) sender receiver :=
    ⟨_, hi, _, hj, by rw [← map_add]; congr 1; ring⟩
  let D := A.snapshot T f s d b hpatch horder
  cases ho : C.offChoice (E.clock (Q-A.referenceOrigin s)) with
  | none =>
    have hsR := C.off_none ho he
    subst receiver
    simp only [Plan.translated, ho, Option.map_none]
    exact (A.diagonal_result T β hpre hpost hpatch horder hX ha hk (hmod _ _ _ ha) hextra hs hr).trans hy.symm
  | some p =>
    have hp := C.off_some ho he
    unfold Plan.translated
    rw [ho, hp]
    exact (transmit_unequal D β x sender.input receiver.output hX).trans hy.symm

end EpisodeOuter
end StarHeight
