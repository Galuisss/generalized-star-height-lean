module

public import StarHeight.Message

/-! State fields for the five stopping cases. The receiving calculation
is based at the extrapolated head of the last complete grid interval. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program

open OAI.GeneralizedStarHeight WordIntervals RightRegular
open EarlyState EpisodeTerminal EpisodeTerminal.Parameters DeepHead DeepStop
open scoped Classical

variable {α W M X ι : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N h : ℕ}
  (P : Program α W M g K r d N)

/-- The two operations depending on the advanced-selection data are
separate from the linear and record operations. -/
structure Mail (α W M X : Type*) [AddCommGroup W] [Monoid M] [Fintype M]
    (g K r d N h : ℕ) (P : Program α W M g K r d N) where
  front : (ℤ → α) → ℤ → ℤ → M → EndMap M
  completed : (ℤ → α) → (ℤ → α) → ℤ → ℤ → V M
  encode : (ℤ → α) → (ℤ → α) → ℤ → ℤ → X
  decode : X → (ℤ → α) → (ℤ → α) → ℤ → ℤ → Option (ℤ × ℤ)
  bit : (ℤ → α) → (ℤ → α) → ℤ → Bool × Bool

variable (B : Mail α W M X g K r d N h P)

def dispatch (m : Message M X g K r h) (f v : ℤ → α) (s k : ℤ)
    (a : Space M × Memory M g K r) : Prop :=
  m.state = P.sendState B.front f v s a.1 a.2 ∧
  m.effective = P.through f v s a.2 ∧
  m.record = P.deepRecord f v s k a.2 ∧
  m.head = B.encode f v s k ∧ (m.standard,m.wrapped) = B.bit f v s

noncomputable def moveRecord (m : Message M X g K r h) (f v : ℤ → α) (k b : ℤ) :=
  Record.pass (P.nextSlots f v b) (product P.T f k b) m.record

/-- At a cut, products before the visible suffix are read on its
periodic continuation. -/
noncomputable def tailProduct (f v : ℤ → α) (k base b : ℤ) :=
  product P.T (complete f v k) (base+40*P.E.scale.width) b

noncomputable def lateTerm (m : Message M X g K r h)
    (f v : ℤ → α) (k base b : ℤ) : Space M :=
  if m.row = .plain then
    match mismatch f v k b with
    | none => 0
    | some q =>
      if P.E.scale.upper ((q-base)%P.E.scale.modulus) ≤ q-base ∧ q-base < P.E.scale.stop then
        P.subtractAt (m.effective * P.tailProduct f v k base b) (B.decode m.head f v base q)
      else 0
  else 0

noncomputable def endShear (m : Message M X g K r h)
    (f v : ℤ → α) (k base b : ℤ) (kind : Kind) : V M :=
  match mismatch f v k b with
  | none => 0
  | some q =>
    if kind = .middle ∨ (m.row ≠ .plain ∧ P.E.scale.restartLength-22*P.E.scale.width ≤ q-base ∧
        q-base < P.E.scale.stop) then B.completed f v base q else 0

noncomputable def firstPartState (m : Message M X g K r h)
    (f v : ℤ → α) (k base : ℤ) :=
  L (P.tailProduct f v k base (base+N)) m.state

noncomputable def deliver (m : Message M X g K r h)
    (f v : ℤ → α) (k base b : ℤ) (kind : Kind) : Space M :=
  match kind with
  | .noDisagreement | .nextSender => P.firstPartState m f v k base
  | .tail | .middle =>
    L (P.tailProduct f v k base b) (shear (P.endShear B m f v k base b kind) m.state) +
      P.lateTerm B m f v k base b
  | .absorb =>
    let t := base+N
    P.act (piece f t b) (P.firstPartState m f v k base) +
      (P.localTerm f t (P.moveRecord m f v k t) + P.lateTerm B m f v k t b)

noncomputable def recordOut (m : Message M X g K r h)
    (f v : ℤ → α) (k b : ℤ) (kind : Kind) :=
  if kind = .nextSender then P.moveRecord m f v k b else none

def arrival (m : Message M X g K r h)
    (f v : ℤ → α) (k base b : ℤ) (kind : Kind) (a : Space M × Memory M g K r) : Prop :=
  a.1 = P.deliver B m f v k base b kind ∧ a.2 = P.recordOut m f v k b kind

def payload (tag : ι → Message M X g K r h) (offset : (ℤ → α) → ι → ℤ) :
    DeepLanguage.Payload α ι (Space M × Memory M g K r) where
  send i f v s a := P.dispatch B (tag i) f v s (P.pivot f v s+offset v i) a
  receive i f v k b := P.arrival B (tag i) f v k (k-offset v i) b

theorem tailProduct_eq {f v : ℤ → α} {k base b : ℤ}
    (ha : LocalMarkers.AgreesOn f v (base+40*P.E.scale.width) k)
    (hu : base+40*P.E.scale.width ≤ b) :
    P.tailProduct f v k base b = product P.T f (base+40*P.E.scale.width) b :=
  (product_congr P.T hu (complete_agrees ha)).symm

end StarHeight.EarlyPlan.Program
