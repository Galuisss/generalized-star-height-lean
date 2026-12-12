module

public import StarHeight.StatePath

/-! State correctness at a complete grid interval, including absorption
of the next episode. The adjustment at the next boundary is the unique
delayed term sent by the first head. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program.Path
open OAI.GeneralizedStarHeight LocalMarkers WordIntervals
open EarlyState EpisodeTerminal EpisodeTerminal.Parameters DeepCross DeepHead DeepStop
open DeepTracking
open scoped Classical

variable {α W M X : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N h : ℕ}
  {P : Program α W M g K r d N} {B : Mail α W M X g K r d N h P}
  {m : Message M X g K r h} {f v : ℤ → α} {s a e t q k b : ℤ} {x : Space M}
  (R : P.Path B m f v s a e x)

include R

theorem standard_at {j : ℕ} (hj : 0 < j) (ht : t = P.pivot f v s+(j:ℤ)*N)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q)
    (hfar : t+40*P.E.scale.width ≤ q) :
    StandardHead P.E f v t ∧ MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center t) q ∧
      AgreesOn f v t q := by
  have hB : P.E.Bounds := P.geometry.bounds
  have hπ := hB.width_pos
  have h₀ : P.E.center s ≤ t := R.margin.trans ((R.ge j hj).trans_eq ht.symm)
  have hbefore := agrees_before_first hq
  have hstd : StandardHead P.E f v t := by
    subst t
    exact R.standard j hj (fun i hi hi' => hbefore i hi (hi'.trans_le hfar))
  have hcen : P.E.center t ≤ q := by
    have hh : P.E.center t - t = P.E.center s - s := by unfold center;ring
    have := R.center_bound
    omega
  have hct := (R.windows.center t).1
  exact ⟨hstd,⟨hq.1,hcen,fun i hi hi' => hq.2.2 _ hi (h₀.trans (hct.trans hi'))⟩,
    fun i hi hi' => hbefore i (h₀.trans hi) hi'⟩

theorem standard_end {j : ℕ} (hj : 0 < j) (ht : t = P.pivot f v s+(j:ℤ)*N)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q)
    (hl : P.E.scale.upper ((q-t)%P.E.scale.modulus) ≤ q-t)
    (hu : q-t < P.E.scale.stop) : P.run.next f t = q+15*P.E.scale.width := by
  have hB : P.E.Bounds := P.geometry.bounds
  have hπ := hB.width_pos
  have hmin := (DeepActual.upper_ge_minimum hB _).trans hl
  have hmax := R.windows.size
  obtain ⟨hstd,hQ,_⟩ := R.standard_at hj ht hq (by omega)
  exact (P.on_band hstd.good hstd.no_marker hstd.seed (P.no_contact_at_standard hstd)
    hQ (by rwa [hstd.normalized]) (by rwa [hstd.normalized])).2

theorem full_stop {j : ℕ} (ht : t = P.pivot f v s+(j:ℤ)*N)
    (hk : k = P.pivot f v s+a+(j:ℤ)*N)
    (hi : P.Insert f v (P.pivot f v s) (P.pivot f v s+a) j)
    (hp : AgreesOn f v (P.E.center s) (t+N)) (he : t+N ≤ e)
    {kind : DeepStop.Kind} (hkind : kind = .noDisagreement ∨ kind = .nextSender) :
    P.run.state f e x (t+N) = P.deliver B m f v k t (t+N) kind := by
  have h := (R.overrun_state ht hk hi hp he).2
  rcases hkind with rfl|rfl <;> exact h

theorem absorb {j : ℕ} (ht : t = P.pivot f v s+(j:ℤ)*N)
    (hk : k = P.pivot f v s+a+(j:ℤ)*N)
    (hi : P.Insert f v (P.pivot f v s) (P.pivot f v s+a) j)
    (hQ : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q)
    (hK : MarkerSearch.FirstAfter {i | f i ≠ v i} k q)
    (hge : t+N ≤ q) (hqe : q < e) (hb : P.run.next f (t+N) = b)
    (hr : P.moveRecord m f v k (t+N) = P.run.record f (t+N)) :
    P.run.state f e x b = P.deliver B m f v k t b .absorb := by
  have he : t+N < e := hge.trans_lt hqe
  have hp : AgreesOn f v (P.E.center s) (t+N) :=
    fun i hi hi' => agrees_before_first hQ _ hi (hi'.trans_le hge)
  obtain ⟨ht',hx⟩ := R.overrun_state ht hk hi hp he.le
  have hnext : t+N = P.pivot f v s+((j+1:ℕ):ℤ)*N := by rw [ht];push_cast;ring
  have hd := R.received (Nat.succ_pos j) hnext hp hQ hK hqe hge (b := b)
    (fun hl hu => hb.symm.trans (R.standard_end (Nat.succ_pos j) hnext hQ hl hu))
  have hh := P.run.state_step f e x ht'
  change P.run.state f e x (P.run.next f (t+N)) =
    P.act (piece f (t+N) (P.run.next f (t+N))) (P.run.state f e x (t+N)) +
    (P.localTerm f (t+N) (P.run.record f (t+N)) +
      Delayed.sum P.E f (P.post f e (P.run.record f)) (t+N)) at hh
  rw [hx,hb,hd,←hr] at hh
  exact hh

end StarHeight.EarlyPlan.Program.Path
