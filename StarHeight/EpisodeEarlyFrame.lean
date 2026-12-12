module

public import StarHeight.Frame
public import StarHeight.EpisodeOuterAssemble
public import StarHeight.EarlyPlan
public import StarHeight.DeepActual

@[expose] public section

namespace StarHeight.EarlyState

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers RightRegular
open EpisodeOuter EpisodeTerminal EpisodeEndpoint
open scoped Classical

variable {α M W : Type*} [Monoid M] [Fintype M] [AddCommGroup W] {g B : ℕ} [NeZero g]

/-- The outer diagonal correction transported to the specified point. -/
noncomputable def diagonal (A : Plan α M g B) (T : FreeMonoid α →* M)
    (β : (Fin g → Entry M) → V M) (f : ℤ → α) (s u : ℤ) : V M :=
  match A.mainAnchors f s with
  | none => 0
  | some anchors => action M (product T f (anchors (Fin.last g)) u)
      (β ((A.products T f s u anchors).entries))

/-- The outer correction at the cut before the terminal suffix. -/
noncomputable def outerCorrection (A : Plan α M g B) (T : FreeMonoid α →* M)
    (E : Parameters α W) (C : ClockTests (Tag M g B) W) (β : (Fin g → Entry M) → V M)
    (f : ℤ → α) (s d Q : ℤ) : V M :=
  match C.offChoice (E.clock (Q - A.referenceOrigin s)) with
  | some (sender, receiver) => receiver.output - action M (A.backward f s * product T f (s+A.earlyEnd) d) sender.input
  | none => diagonal A T β f s d

noncomputable def sigma (A : Plan α M g B) (T : FreeMonoid α →* M)
    (E : Parameters α W) (C : ClockTests (Tag M g B) W) (β : (Fin g → Entry M) → V M)
    (f : ℤ → α) (s u : ℤ) : V M :=
  let R := E.evaluate f s
  let d := R.ending - tailWidth E
  if R.regular then action M (product T f d u) (outerCorrection A T E C β f s d R.anchor) else 0

noncomputable def complete (f v : ℤ → α) (q : ℤ) : ℤ → α :=
  fun i => if i < q then v i else f i

@[simp] theorem complete_before (f v : ℤ → α) {q i : ℤ} (hi : i < q) : complete f v q i = v i :=
  ite_eq_left hi

@[simp] theorem complete_after (f v : ℤ → α) {q i : ℤ} (hi : q ≤ i) : complete f v q i = f i :=
  ite_eq_right (not_lt.mpr hi)

theorem complete_agrees {f v : ℤ → α} {l q b : ℤ} (h : AgreesOn f v l q) :
    AgreesOn f (complete f v q) l b := by
  intro i hi _
  by_cases hq : i < q
  · rw [complete_before f v hq]
    exact h i hi hq
  · rw [complete_after f v (le_of_not_gt hq)]

theorem complete_congr {f f' v : ℤ → α} {q l b : ℤ}
    (h : AgreesOn f f' l b) : AgreesOn (complete f v q) (complete f' v q) l b := by
  intro i hi hi'
  by_cases hq : i < q
  · rw [complete_before f v hq,complete_before f' v hq]
  · rw [complete_after f v (le_of_not_gt hq),complete_after f' v (le_of_not_gt hq)]
    exact h i hi hi'

theorem complete_translate (f v : ℤ → α) (q a : ℤ) :
    complete (StreamShift.shift f a) (StreamShift.shift v a) (q+a) = StreamShift.shift (complete f v q) a := by
  funext i
  simp only [complete,StreamShift.shift,show i < q+a ↔ i-a < q by omega]

/-- Correction for the episode starting at the standard phase of the continuation. -/
noncomputable def completedCorrection (A : Plan α M g B) (T : FreeMonoid α →* M)
    (E : Parameters α W) (C : ClockTests (Tag M g B) W) (β : (Fin g → Entry M) → V M)
    (f v : ℤ → α) (base q : ℤ) : V M :=
  sigma A T E C β (complete f v q) base (base+40*E.scale.width)

/-- The common endpoint and tail used by a first-family heading. -/
noncomputable def rho (A : Plan α M g B) (T : FreeMonoid α →* M)
    (E : Parameters α W) (C : ClockTests (Tag M g B) W) (β : (Fin g → Entry M) → V M)
    (f : ℤ → α) (s : ℤ) : V M :=
  let R := E.evaluate f s
  match R.seed, R.disagreement with
  | some v, some q =>
    if R.ending = q+15*E.scale.width ∧ E.scale.restartLength-22*E.scale.width ≤ q-R.base ∧
        q-R.base < E.scale.stop then
      completedCorrection A T E C β f v R.base q
    else 0
  | _, _ => 0

noncomputable def commonTail (A : Plan α M g B) (T : FreeMonoid α →* M)
    (E : Parameters α W) (C : ClockTests (Tag M g B) W) (β : (Fin g → Entry M) → V M)
    (f : ℤ → α) (s : ℤ) : EndMap M :=
  let R := E.evaluate f s
  (L (product T f (R.base+40*E.scale.width) R.ending)).comp (shear (rho A T E C β f s))

/-- The regular terminal-window exception for an unmarked origin with marked contact. -/
def MarkedException (E : Parameters α W) (f : ℤ → α) (s h : ℤ) : Prop :=
  let R := E.evaluate f s
  E.exceptional f s ∧ ¬ E.headFault f s ∧ E.η f s = none ∧ E.η f h ≠ none ∧
    ∃ q, R.disagreement = some q ∧
      E.scale.restartLength - 19*E.scale.width ≤ q-E.headBase f h

variable (A : Plan α M g B) (T : FreeMonoid α →* M) (E : Parameters α W)
  (C : ClockTests (Tag M g B) W) (β : (Fin g → Entry M) → V M)

/-- The first-family head and its common final map. -/
noncomputable def familyOne (f : ℤ → α) (s : ℤ) : Frame M :=
  let u := (E.evaluate f s).base+40*E.scale.width
  ⟨fun m => (shear (sigma A T E C β f s u-rho A T E C β f s)).comp
      (L (m*product T f (s+A.earlyEnd) u)), commonTail A T E C β f s⟩

/-- The front map at a contact, evaluated with any effective early product. -/
noncomputable def contactFront (f : ℤ → α) (s h : ℤ) (m : M) : EndMap M :=
  let u := (E.evaluate f h).base+40*E.scale.width
  let σ := if E.η f h = none then 0 else diagonal A T β f s u
  (shear σ).comp (L (m*product T f (s+A.earlyEnd) u))

noncomputable def atContact (f : ℤ → α) (s h : ℤ) : Frame M :=
  ⟨contactFront A T E β f s h, commonTail A T E C β f h⟩

theorem atContact_tail (f : ℤ → α) (s h : ℤ) :
    (atContact A T E C β f s h).tail = (familyOne A T E C β f h).tail := rfl

noncomputable def familyTwo (f : ℤ → α) (s : ℤ) : Frame M :=
  let R := E.evaluate f s
  ⟨fun m => (shear (sigma A T E C β f s R.ending)).comp
      (L (m*product T f (s+A.earlyEnd) R.ending)), LinearMap.id⟩

/-- Alternate episode action after substituting the effective early product. -/
noncomputable def frame (contact : (ℤ → α) → ℤ → Option ℤ) (f : ℤ → α) (s : ℤ) : Frame M :=
  if E.headFault f s then familyOne A T E C β f s else
    match contact f s with
    | some h => if (E.evaluate f s).regular = false ∨ MarkedException E f s h
      then atContact A T E C β f s h else familyTwo A T E C β f s
    | none => familyTwo A T E C β f s

theorem frame_familyOne {contact : (ℤ → α) → ℤ → Option ℤ} {f : ℤ → α} {s : ℤ}
    (h : E.headFault f s) : frame A T E C β contact f s = familyOne A T E C β f s := by simp [frame,h]

theorem frame_contact {contact : (ℤ → α) → ℤ → Option ℤ} {f : ℤ → α} {s h : ℤ}
    (hh : ¬ E.headFault f s) (hc : contact f s = some h)
    (huse : (E.evaluate f s).regular = false ∨ MarkedException E f s h) :
    frame A T E C β contact f s = atContact A T E C β f s h := by simp [frame,hh,hc,huse]

theorem frame_no_contact {contact : (ℤ → α) → ℤ → Option ℤ} {f : ℤ → α} {s : ℤ}
    (hh : ¬ E.headFault f s) (hc : contact f s = none) :
    frame A T E C β contact f s = familyTwo A T E C β f s := by simp [frame,hh,hc]

theorem familyOne_apply (f : ℤ → α) (s : ℤ) (m : M) (x : Space M) :
    let R := E.evaluate f s
    let u := R.base+40*E.scale.width
    (familyOne A T E C β f s).apply m x =
      L (product T f u R.ending) (shear (sigma A T E C β f s u)
        (L (m*product T f (s+A.earlyEnd) u) x)) := by
  dsimp only [familyOne,Frame.apply,commonTail,LinearMap.comp_apply]
  exact common_tail _ _ _ _ x

theorem familyTwo_restart {f : ℤ → α} {s : ℤ} (he : (E.evaluate f s).regular = false)
    (m : M) (x : Space M) : (familyTwo A T E C β f s).apply m x =
      L (m*product T f (s+A.earlyEnd) (E.evaluate f s).ending) x := by
  simp [familyTwo,Frame.apply,sigma,he]

theorem outerCorrection_eq (f : ℤ → α) (s d b Q : ℤ)
    (hp : A.forward f s * A.backward f s * product T f (s+A.earlyEnd) d = product T f (s+A.earlyEnd) d)
    (ho : ∀ a, A.mainAnchors f s = some a → Monotone a ∧ s+A.earlyEnd ≤ a 0 ∧ a (Fin.last g) ≤ d) :
    outerCorrection A T E C β f s d Q = baseCorrection (A.snapshot T f s d b hp ho) β
      ((C.offChoice (E.clock (Q - A.referenceOrigin s))).map fun p => (p.1.input,p.2.output)) := by
  unfold outerCorrection
  cases he : C.offChoice (E.clock (Q - A.referenceOrigin s)) with
  | none => cases ha : A.mainAnchors f s <;> simp [baseCorrection,Plan.snapshot,diagonal,ha,Plan.products]
  | some p => cases p; rfl

/-- Moving the correction through a physical product preserves the lifted update. -/
theorem sigma_transport (f : ℤ → α) (s u : ℤ)
    (hd : (E.evaluate f s).regular = true → (E.evaluate f s).ending-tailWidth E ≤ u)
    (hu : u ≤ (E.evaluate f s).ending) :
    sigma A T E C β f s (E.evaluate f s).ending =
      action M (product T f u (E.evaluate f s).ending) (sigma A T E C β f s u) := by
  dsimp only [sigma]
  split_ifs with h
  · rw [product_append T f (hd h) hu, action_mul,LinearMap.comp_apply]
  · simp

theorem familyTwo_apply (f : ℤ → α) (s : ℤ) (m : M) (x : Space M) :
    let b := (E.evaluate f s).ending
    (familyTwo A T E C β f s).apply m x =
      shear (sigma A T E C β f s b) (L (m*product T f (s+A.earlyEnd) b) x) := rfl

theorem familyOne_eq_familyTwo (f : ℤ → α) (s : ℤ) (m : M) (x : Space M)
    (h₀ : s+A.earlyEnd ≤ (E.evaluate f s).base+40*E.scale.width)
    (h₁ : (E.evaluate f s).base+40*E.scale.width ≤ (E.evaluate f s).ending)
    (h₂ : (E.evaluate f s).regular = true →
        (E.evaluate f s).ending-tailWidth E ≤ (E.evaluate f s).base+40*E.scale.width) :
    (familyOne A T E C β f s).apply m x = (familyTwo A T E C β f s).apply m x := by
  rw [familyOne_apply,familyTwo_apply,L_transport,L_append,sigma_transport A T E C β f s _ h₂ h₁,
    mul_assoc,←product_append T f h₀ h₁]

theorem diagonal_transport (f : ℤ → α) (s d u : ℤ) (hdu : d ≤ u)
    (ha : ∀ a, A.mainAnchors f s = some a → a (Fin.last g) ≤ d) :
    diagonal A T β f s u = action M (product T f d u) (diagonal A T β f s d) := by
  unfold diagonal
  cases h : A.mainAnchors f s with
  | none => simp
  | some a =>
    simp only [Plan.products]
    rw [product_append T f (ha a h) hdu,action_mul,LinearMap.comp_apply]

theorem atContact_eq_regular (f : ℤ → α) (s h : ℤ) (m : M) (x : Space M)
    (hη : E.η f h ≠ none) (hr : (E.evaluate f s).regular = true)
    (he : (E.evaluate f h).ending = (E.evaluate f s).ending)
    (hρ : rho A T E C β f h = 0)
    (hC : C.offChoice (E.clock ((E.evaluate f s).anchor - A.referenceOrigin s)) = none)
    (h₀ : s+A.earlyEnd ≤ (E.evaluate f h).base+40*E.scale.width)
    (h₁ : (E.evaluate f h).base+40*E.scale.width ≤ (E.evaluate f h).ending)
    (h₂ : (E.evaluate f s).ending-tailWidth E ≤ (E.evaluate f h).base+40*E.scale.width)
    (ha : ∀ a, A.mainAnchors f s = some a → a (Fin.last g) ≤ (E.evaluate f s).ending-tailWidth E) :
    (atContact A T E C β f s h).apply m x = (familyTwo A T E C β f s).apply m x := by
  rw [familyTwo_apply]
  unfold atContact Frame.apply contactFront commonTail
  simp only [LinearMap.comp_apply,ite_eq_right hη,hρ,shear_apply,smul_zero,add_zero]
  let u := (E.evaluate f h).base+40*E.scale.width
  have hDiag : sigma A T E C β f s u = diagonal A T β f s u := by
    unfold sigma outerCorrection
    simp only [hr,ite_true,hC]
    exact (diagonal_transport A T β f s _ _ h₂ ha).symm
  have hf : L (product T f u (E.evaluate f h).ending)
      (shear (diagonal A T β f s u) (L (m*product T f (s+A.earlyEnd) u) x)) =
      shear (sigma A T E C β f s (E.evaluate f s).ending)
        (L (m*product T f (s+A.earlyEnd) (E.evaluate f s).ending) x) := by
    rw [←hDiag,he,L_transport,L_append,sigma_transport A T E C β f s u (fun _ => h₂) (he ▸ h₁),
      mul_assoc,←product_append T f h₀ (he ▸ h₁)]
  simpa only [shear_apply] using hf


/-- The contact correction transported through its shared tail. -/
noncomputable def contactCorrection (f : ℤ → α) (s h : ℤ) : V M :=
  let u := (E.evaluate f h).base+40*E.scale.width
  let σ := if E.η f h = none then 0 else diagonal A T β f s u
  action M (product T f u (E.evaluate f h).ending) (σ + rho A T E C β f h)

theorem contact_apply_lift (f : ℤ → α) (s h : ℤ) (m : M) (x : Space M)
    (hI : s ≤ s+A.earlyEnd) (hU : s+A.earlyEnd ≤ (E.evaluate f h).base+40*E.scale.width)
    (hE : (E.evaluate f h).base+40*E.scale.width ≤ (E.evaluate f h).ending) :
    (atContact A T E C β f s h).apply (m*product T f s (s+A.earlyEnd)) x =
      OAI.GeneralizedStarHeight.Homogenization.lift (action M (m*product T f s (E.evaluate f h).ending))
        (contactCorrection A T E C β f s h) x := by
  let u := (E.evaluate f h).base+40*E.scale.width
  let b := (E.evaluate f h).ending
  let σ := if E.η f h = none then 0 else diagonal A T β f s u
  let ρ := rho A T E C β f h
  change L (product T f u b) (shear ρ (shear σ
    (L ((m*product T f s (s+A.earlyEnd))*product T f (s+A.earlyEnd) u) x))) = _
  rw [mul_assoc m,←product_append T f hI hU]
  have hs (y : Space M) : shear ρ (shear σ y) = shear (σ+ρ) y := by simp [smul_add,add_assoc]
  rw [hs,L_transport,L_append,mul_assoc m,←product_append T f (hI.trans hU) hE]
  simp [OAI.GeneralizedStarHeight.Homogenization.lift,contactCorrection,u,b,σ,ρ]

theorem familyTwo_apply_lift (f : ℤ → α) (s : ℤ) (m : M) (x : Space M)
    (hI : s ≤ s+A.earlyEnd) (hE : s+A.earlyEnd ≤ (E.evaluate f s).ending) :
    (familyTwo A T E C β f s).apply (m*product T f s (s+A.earlyEnd)) x =
      OAI.GeneralizedStarHeight.Homogenization.lift (action M (m*product T f s (E.evaluate f s).ending))
        (sigma A T E C β f s (E.evaluate f s).ending) x := by
  rw [familyTwo_apply,mul_assoc,←product_append T f hI hE]
  simp [OAI.GeneralizedStarHeight.Homogenization.lift]

theorem familyTwo_no_contact {contact : (ℤ → α) → ℤ → Option ℤ} {f : ℤ → α} {s : ℤ}
    (hh : ¬ E.headFault f s)
    (hc : ∀ h, contact f s = some h → ¬ ((E.evaluate f s).regular = false ∨ MarkedException E f s h)) :
    frame A T E C β contact f s = familyTwo A T E C β f s := by
  unfold frame
  rw [ite_eq_right hh]
  cases h : contact f s with
  | none => rfl
  | some j => exact ite_eq_right (hc j h)


/-- An effective early product affects the linear part of the frame only. -/

theorem frame_zero_input (contact : (ℤ → α) → ℤ → Option ℤ) (f : ℤ → α) (s : ℤ) (m m' : M) :
    (frame A T E C β contact f s).apply m (0,1) = (frame A T E C β contact f s).apply m' (0,1) := by
  have h₂ : (familyTwo A T E C β f s).apply m (0,1) = (familyTwo A T E C β f s).apply m' (0,1) := by
    simp only [familyTwo_apply,L_apply,map_zero]
  by_cases hf : E.headFault f s
  · rw [frame_familyOne A T E C β hf]
    simp only [familyOne,Frame.apply,LinearMap.comp_apply,L_apply,map_zero]
  · cases hc : contact f s with
    | none => simpa only [frame_no_contact A T E C β hf hc] using h₂
    | some h =>
      by_cases hUse : (E.evaluate f s).regular = false ∨ MarkedException E f s h
      · rw [frame_contact A T E C β hf hc hUse]
        simp only [atContact,Frame.apply,contactFront,LinearMap.comp_apply,L_apply,map_zero]
      · have hEq := familyTwo_no_contact A T E C β hf (fun t ht => Option.some.inj (hc.symm.trans ht) ▸ hUse)
        rw [hEq]
        exact h₂


end StarHeight.EarlyState
