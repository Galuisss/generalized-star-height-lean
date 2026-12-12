module

public import StarHeight.EarlyUpdate
public import StarHeight.History
public import StarHeight.Delayed
public import StarHeight.RunReads

/-! Sections 7–8. The complete state recursion. It uses the ordinary
episode parsing and makes no choices of expression cuts. -/

@[expose] public section
namespace StarHeight.EarlyPlan

open OAI.GeneralizedStarHeight RightRegular WordIntervals LocalMarkers
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeTuple EarlyState
open scoped Classical Computability

abbrev Memory (M : Type*) (g K r : ℕ) := Option (Record (Slot M g K r) M g)

structure Program (α W M : Type*) [AddCommGroup W] [Monoid M] [Fintype M] (g K r d N : ℕ) where
  A : Parameters α W
  S : Scheme α M g K r
  T : FreeMonoid α →* M
  layout : Record.Layout (Slot M g K r) g d N (Fintype.card M)
  placed : ∀ i, layout.position i = S.position i
  interval : ∀ i, layout.index i = i.1.2.1.j
  geometry : S.MatchBounds A
  length : A.scale.restartLength = N
  long : 11*A.scale.width < A.scale.restartLength
  β : Shift M (Space M) (ZMod 2) g
  F : (ℤ → α) → ℤ → Frame M
  shift : List α → V M

namespace Program
variable {α W M : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N : ℕ}
  (P : Program α W M g K r d N)

noncomputable def E := P.S.terminal P.A

def I := P.layout.boundary (Fin.last g)

def Δ : Set ℤ :=
  {z | ∃ p ∈ P.S.positions, ∃ p' ∈ P.S.positions, z = p-p'}

def middle (f : ℤ → α) (s : ℤ) : Prop :=
  P.E.exceptional f s ∧ P.E.η f s = none ∧
    ∃ v q, P.E.seed f (P.E.center s) = some v ∧ (P.E.evaluate f s).disagreement = some q ∧
      65 * P.E.scale.restartLength ≤ 100 * (q - P.E.normalize v s) ∧
      DeepHead.Near P.E v P.Δ s ∧ AgreesOn f v (s+P.I) q

def bridge (f : ℤ → α) (s : ℤ) : Prop :=
  (P.E.evaluate f s).regular = false ∧ (P.E.evaluate f s).ending = s+N ∧
    ∃ p ∈ P.S.positions, SmallPeriodic d f (s+p) (s+N)

noncomputable def tuple (f : ℤ → α) (s : ℤ) (r₀ : Memory M g K r) :=
  Record.effective P.T f P.layout s r₀

noncomputable def localTerm (f : ℤ → α) (s : ℤ) (r₀ : Memory M g K r) :=
  P.S.correction P.A f (P.middle f) (P.F f) P.β s (P.tuple f s r₀)

/-- Removing the complete intervening turns advances the disagreement,
including the actual letters of the adjustment window. -/
def advanced (f : ℤ → α) (q a : ℤ) (i : ℤ) := if i < q-a then f i else f (i+a)

def source (f : ℤ → α) (s : ℤ) : Prop :=
  (P.E.evaluate f s).regular = false ∧ ¬P.E.headFault f s ∧
  P.S.contact P.A f s = none ∧ ¬P.bridge f s

def targets (f : ℤ → α) (e s t q : ℤ) : Prop :=
  P.source f s ∧ ∃ v, P.E.seed f (P.E.center s) = some v ∧
    mismatch f v (P.E.center s) e = some q ∧
    (∃ j : ℕ, 0 < j ∧ t = P.E.normalize v s + (j:ℤ)*N) ∧
    P.E.scale.upper ((q-t)%P.E.scale.modulus) ≤ q-t ∧ q-t < P.E.scale.stop

noncomputable def post (f : ℤ → α) (e : ℤ) (records : ℤ → Memory M g K r) (s t : ℤ) : Space M :=
  if h : ∃ q, P.targets f e s t q then
    let a := t - P.E.headBase f s
    let f' := advanced f h.choose a
    P.S.correction P.A f' (P.middle f') (P.F f') P.β s (P.tuple f s (records s))
  else 0

noncomputable def act (w : List α) : Space M →+ Space M :=
  (OAI.GeneralizedStarHeight.Homogenization.lift
    (action M (P.T (FreeMonoid.ofList w))) (P.shift w) (K := ZMod 2)).toAddMonoidHom

noncomputable def run : Run α W (Space M) (Memory M g K r) where
  terminal := P.E
  bounds := P.geometry.bounds
  long := P.long
  initial := none
  advance f := Record.join P.T f P.layout
  act := P.act
  delta f e records s := P.localTerm f s (records s) + Delayed.sum P.E f (P.post f e records) s

def clear (f : ℤ → α) (e s : ℤ) : Prop :=
  Delayed.Clear P.E f (P.post f e (P.run.record f)) s

theorem no_post {f : ℤ → α} {s : ℤ} (h : ¬P.source f s) (e : ℤ)
    (records : ℤ → Memory M g K r) (t : ℤ) : P.post f e records s t = 0 := by
  have hn : ¬∃ q, P.targets f e s t q := fun ⟨_,ht⟩ => h ht.1
  rw [post,dite_eq_right hn]

theorem clear_step {f : ℤ → α} {s e : ℤ} (hb : P.run.Reach f s)
    (hc : P.clear f e s) (hn : ¬ P.source f s) : P.clear f e (P.run.next f s) :=
  Delayed.next_clear f _ hb hc (fun t _ => P.no_post hn _ _ t)

theorem targets_unique {f : ℤ → α} {e s t q t' q' : ℤ}
    (h : P.targets f e s t q) (h' : P.targets f e s t' q') : t = t' ∧ q = q' := by
  obtain ⟨_,v,hv,hq,⟨i,_,hi⟩,hl,hu⟩ := h
  obtain ⟨_,w,hw,hq',⟨j,_,hj⟩,hl',hu'⟩ := h'
  obtain rfl := Option.some.inj (hv.symm.trans hw)
  obtain rfl := Option.some.inj (hq.symm.trans hq')
  refine ⟨?_,rfl⟩
  have hB : P.E.Bounds := P.geometry.bounds
  have hh := P.run.long
  change 11*P.E.scale.width < P.E.scale.restartLength at hh
  have hπ := hB.width_pos
  have h₁ := (DeepActual.upper_ge_minimum hB _).trans hl
  have h₂ := (DeepActual.upper_ge_minimum hB _).trans hl'
  have hN : P.E.scale.restartLength = N := P.length
  unfold EpisodeEndpoint.Scale.stop at hu hu'
  rcases lt_trichotomy i j with h|rfl|h
  · have he : ((i:ℤ)+1)*N ≤ (j:ℤ)*N :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    rw [add_mul,one_mul] at he
    omega
  · omega
  · have he : ((j:ℤ)+1)*N ≤ (i:ℤ)*N :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    rw [add_mul,one_mul] at he
    omega

theorem post_eq {f : ℤ → α} {e s t q : ℤ} (h : P.targets f e s t q)
    (records : ℤ → Memory M g K r) :
    let f' := advanced f q (t-P.E.headBase f s)
    P.post f e records s t =
      P.S.correction P.A f' (P.middle f') (P.F f') P.β s (P.tuple f s (records s)) := by
  have hh : ∃ q, P.targets f e s t q := ⟨q,h⟩
  simp only [post,dite_eq_left hh,(P.targets_unique hh.choose_spec h).2]

theorem update {f : ℤ → α} {e s : ℤ} (hs : P.run.Reach f s) (hc : P.clear f e s)
    (x : Space M) :
    P.run.state f e x (P.run.next f s) =
      P.act (piece f s (P.run.next f s)) (P.run.state f e x s) +
      P.localTerm f s (P.run.record f s) := by
  have h := P.run.state_step f e x hs
  change _ = P.act _ _ + (P.localTerm f s (P.run.record f s) +
    Delayed.sum P.E f (P.post f e (P.run.record f)) s) at h
  rwa [Delayed.none_now _ _ _ hc,add_zero] at h

end Program
end StarHeight.EarlyPlan
