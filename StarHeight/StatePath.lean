module

public import StarHeight.GridLate

/-! Transport across whole restarts. The accepting path has a canonical
state before reading the optional extra episode. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program
open OAI.GeneralizedStarHeight LocalMarkers WordIntervals
open EarlyState EpisodeTerminal EpisodeTerminal.Parameters DeepCross DeepHead DeepStop
open DeepTracking DeepGridTrajectory
open scoped Classical

variable {α W M X : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N h : ℕ}
  (P : Program α W M g K r d N) (B : Mail α W M X g K r d N h P)

structure Path (m : Message M X g K r h) (f v : ℤ → α) (s a e : ℤ) (x : Space M) : Prop where
  windows : P.GridWindows
  small : P.SmallWindows
  inset : P.inset
  contacts : P.Contacts B
  actual : P.RegularRun f e
  start : P.run.Reach f s
  before : s < e
  clear : P.clear f e s
  sender : Sender P.E f v (fun _ _ => True) P.Δ P.I s a (P.contactOrigin f s) m.middle
  row : m.row = (data P.E f v s (P.contactOrigin f s)).row
  dispatch : P.dispatch B m f v s (P.pivot f v s+a) (P.run.state f e x s,P.run.record f s)
  margin : P.E.center s ≤ P.point f v s
  center_bound : P.E.center s ≤ s + 40*P.E.scale.width
  early : s+P.I ≤ P.point f v s
  fit : a ≤ P.E.scale.restartLength
  standard : ∀ i : ℕ, 0 < i → let z := P.pivot f v s + (i:ℤ)*N
    AgreesOn f v (P.E.center s) (z+40*P.E.scale.width) → StandardHead P.E f v z
  advanced : ∀ j : ℕ, let z := P.pivot f v s+(j:ℤ)*N
    ∀ q, MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q →
    P.S.contact P.A f s = none →
    P.E.scale.upper ((q-z)%P.E.scale.modulus) ≤ q-z ∧ q-z < P.E.scale.stop →
    P.AdvancedAt B m f v s z q

namespace Path
variable {P B} {m : Message M X g K r h}
  {f v : ℤ → α} {s a e t q k b : ℤ} {x : Space M}
  (R : P.Path B m f v s a e x)

include R

theorem plain : m.row = .plain ↔ P.S.contact P.A f s = none := by
  rw [R.row,contactOrigin]
  cases P.S.contact P.A f s with
  | none => simp
  | some p =>
    simp only [Option.map_some,data]
    cases P.E.η f p.2 <;> simp

theorem ge (j : ℕ) (hj : 0 < j) :
    P.point f v s ≤ P.pivot f v s + (j:ℤ)*N := by
  have hlong := R.windows.size
  have hB : P.E.Bounds := P.geometry.bounds
  have := hB.width_pos
  have hN : P.E.scale.restartLength = N := P.length
  have h₁ : (N:ℤ) ≤ (j:ℤ)*N := by exact_mod_cast Nat.le_mul_of_pos_left _ hj
  unfold point
  omega

theorem full {j : ℕ} (hj : 0 < j) (ht : t = P.pivot f v s + (j:ℤ)*N)
    (hp : AgreesOn f v (P.E.center s) t) (he : t ≤ e) :
    P.run.Reach f t ∧ P.run.state f e x t = L (product P.T f (P.point f v s) t) m.state := by
  have hN : P.E.scale.restartLength = N := P.length
  have hlong := R.windows.size
  have hB : P.E.Bounds := P.geometry.bounds
  have := hB.width_pos
  subst t
  rw [←hN] at hp he ⊢
  refine P.full_grid B R.contacts R.sender R.dispatch R.start R.clear R.actual (by omega)
    (fun t => (R.windows.center t).1) j hj hp he ?_
  intro i hi hij
  rw [hN]
  apply R.standard _ hi
  rw [hN] at hp
  have hgap := mul_le_mul_of_nonneg_right (show (i:ℤ)+1 ≤ j by omega) (by positivity : (0:ℤ) ≤ N)
  rw [add_mul,one_mul] at hgap
  exact fun z hz hz' => hp z hz (by omega)

theorem overrun_state {j : ℕ} (ht : t = P.pivot f v s + (j:ℤ)*N)
    (hk : k = P.pivot f v s+a+(j:ℤ)*N)
    (hi : P.Insert f v (P.pivot f v s) (P.pivot f v s+a) j)
    (hp : AgreesOn f v (P.E.center s) (t+N)) (he : t+N ≤ e) :
    P.run.Reach f (t+N) ∧ P.run.state f e x (t+N) = P.firstPartState m f v k t := by
  have heq : t+N = P.pivot f v s + ((j+1:ℕ):ℤ)*N := by rw [ht];push_cast;ring
  obtain ⟨hb,hstate⟩ := R.full (Nat.succ_pos j) heq hp he
  refine ⟨hb,hstate.trans ?_⟩
  have ha := R.fit
  have hN : P.E.scale.restartLength = N := P.length
  have hprod := hi.same (b := t+N) (by push_cast;omega)
  have he' : P.pivot f v s + ((j*N:ℕ):ℤ) = t := by push_cast;omega
  have hk' : P.pivot f v s + a + ((j*N:ℕ):ℤ) = k := by push_cast;omega
  rw [he',hk'] at hprod
  rw [point,hprod,firstPartState]

theorem full_before {j : ℕ} (hj : 0 < j) (ht : t = P.pivot f v s+(j:ℤ)*N)
    (hp : AgreesOn f v (P.E.center s) t) :
    (P.E.evaluate f s).regular = false := by
  have hB : P.E.Bounds := P.geometry.bounds
  have hπ := hB.width_pos
  have hn := (hB.normalization v s).2
  have hbase : s-5*P.E.scale.width ≤ P.pivot f v s := (sender_base_range hB R.sender).1
  have hN : P.E.scale.restartLength = N := P.length
  have hj' : (N:ℤ) ≤ (j:ℤ)*N := by exact_mod_cast Nat.le_mul_of_pos_left _ hj
  apply (first_full_restart R.sender _ _ _).1
  · change AgreesOn f v _ (P.pivot f v s+P.E.scale.restartLength)
    exact fun i hi hi' => hp i hi (by omega)
  · change _ ≤ P.pivot f v s+P.E.scale.restartLength
    unfold EpisodeEndpoint.Scale.stop
    omega
  · unfold EpisodeEndpoint.Scale.stop
    omega

theorem received {j : ℕ} (hj : 0 < j) (ht : t = P.pivot f v s+(j:ℤ)*N)
    (hp : AgreesOn f v (P.E.center s) t)
    (hQ : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q)
    (hk : MarkerSearch.FirstAfter {i | f i ≠ v i} k q)
    (hqe : q < e) (_htq : t ≤ q)
    (hend : P.E.scale.upper ((q-t)%P.E.scale.modulus) ≤ q-t →
      q-t < P.E.scale.stop → b = q+15*P.E.scale.width) :
    Delayed.sum P.E f (P.post f e (P.run.record f)) t = P.lateTerm B m f v k t b := by
  have hN : P.E.scale.restartLength = N := P.length
  have hstd : ∀ i : ℕ, 0 < i → i < j →
      StandardHead P.E f v (P.pivot f v s + (i:ℤ)*P.E.scale.restartLength) := by
    intro i hi hij
    rw [hN]
    apply R.standard _ hi
    intro z hz hz'
    have he := mul_le_mul_of_nonneg_right (show (i:ℤ)+1 ≤ j by omega) (by positivity : (0:ℤ) ≤ N)
    rw [add_mul,one_mul] at he
    have hlong := R.windows.size
    have hB : P.E.Bounds := P.geometry.bounds
    have := hB.width_pos
    exact hp _ hz (by omega)
  rw [P.grid_delivery R.windows R.sender R.start R.clear j hj (by rwa [hN]) hp hstd]
  symm
  refine P.send_post B R.contacts R.windows R.small R.inset R.sender
    (R.full_before hj ht hp) R.plain R.dispatch.2.1
    (fun z hz hz' => agrees_before_first hQ _ (R.margin.trans hz) hz') R.early hk hQ hqe j hj ht ?_
  intro hc hgate
  refine ⟨?_,hend hgate.1 hgate.2⟩
  rw [ht] at hgate ⊢
  exact R.advanced j q hQ hc hgate

end Path
end StarHeight.EarlyPlan.Program
