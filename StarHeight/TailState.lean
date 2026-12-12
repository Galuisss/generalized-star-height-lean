module

public import StarHeight.LastState

/-! Decoded first-rule stops. The marked gate is measured from the
contact base, and the other two gates recover the initial normalization. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program.Path
open OAI.GeneralizedStarHeight LocalMarkers WordIntervals
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint EarlyState
open DeepStop DeepHead DeepCross DeepTracking DeepActual
open scoped Classical

variable {α W M X : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N h : ℕ}
  {P : Program α W M g K r d N} {B : Mail α W M X g K r d N h P}
  {m : Message M X g K r h} {f v : ℤ → α} {s a e t q k b δ : ℤ} {x : Space M}
  (R : P.Path B m f v s a e x)

include R

theorem tail_state (C : P.Completion B) {j : ℕ}
    (ht : t = P.pivot f v s + (j:ℤ)*N) (hk : k = P.pivot f v s+a+(j:ℤ)*N)
    (hi : P.Insert f v (P.pivot f v s) (P.pivot f v s+a) j)
    (hQ : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q)
    (hK : MarkerSearch.FirstAfter {i | f i ≠ v i} k q)
    (hqe : q < e) (hrange : q-t < P.E.scale.restartLength)
    (hpass : TailTest P.E.scale ⟨m.row,m.middle,δ⟩ (q-t))
    (hshift : m.row ≠ .marked → δ = P.pivot f v s - P.E.normalize v s)
    (hδ : δ ≤ P.E.scale.width)
    (hmarked : m.row = .marked → P.E.normalize v s - 4*P.E.scale.width ≤ P.pivot f v s)
    (hcen : ∀ l u, P.S.contact P.A f s = some (l,u) → P.E.center u ≤ q)
    (haux : ∀ l u y, P.S.contact P.A f s = some (l,u) → P.E.η f u = some y → y+P.E.auxiliary ≤ q) :
    let b := tailEnd P.E.scale t q
    P.run.state f e x b = P.deliver B m f v k t b .tail := by
  have hB : P.E.Bounds := P.geometry.bounds
  have hπ := hB.width_pos
  have hsize := R.windows.size
  have hqb : q < tailEnd P.E.scale t q := by unfold tailEnd;split <;> omega
  have htest (h : m.row ≠ .marked) :
      P.E.scale.upper ((q-t+δ)%P.E.scale.modulus) ≤ q-t+δ := by
    cases hrow : m.row <;> simp_all only [TailTest,ne_eq,not_true_eq_false,reduceCtorEq]
  have hmark (h : m.row = .marked) : P.E.scale.restartLength-19*P.E.scale.width ≤ q-t := by
    simpa only [TailTest,h] using hpass
  have hd : P.E.scale.restartLength-22*P.E.scale.width ≤ q-t := by
    by_cases hm : m.row = .marked
    · have := hmark hm;omega
    have := (upper_ge_minimum hB _).trans (htest hm)
    omega
  by_cases hj : j = 0
  · subst j
    simp only [Nat.cast_zero,zero_mul,add_zero] at ht hk
    subst t k
    have hw : AgreesOn f v (P.point f v s) (P.pivot f v s+a) := by
      simpa only [point,Nat.zero_mul,Nat.cast_zero,add_zero] using hi.pure
    have hplain (h : m.row ≠ .marked) :
        P.E.scale.upper ((q-P.E.normalize v s)%P.E.scale.modulus) ≤ q-P.E.normalize v s := by
      have heq : q-P.pivot f v s+δ=q-P.E.normalize v s := by rw [hshift h];ring
      simpa only [heq] using htest h
    have he : P.run.next f s = tailEnd P.E.scale (P.pivot f v s) q := by
      by_cases h : m.row = .marked
      · exact marked_initial_tail R.sender hB (hmark h) (hmarked h) hQ
      exact (initial_restart_tail R.sender hπ hQ (hplain h)).2
    dsimp only
    cases hc : P.S.contact P.A f s with
    | none =>
      have hn := R.plain.mpr hc
      have hs := hplain (by rw [hn];decide)
      rw [← (P.plain_pivot R.sender hc).1] at hs
      exact R.initial_plain hc hQ hK hs he hqb rfl hw
    | some pair =>
      obtain ⟨l,u⟩ := pair
      exact R.initial_contact hc hQ hK (R.initial_contact_use hc hQ hplain hmark)
        he hqb rfl (hcen l u hc) (haux l u · hc) hw
  have hj' := Nat.pos_of_ne_zero hj
  obtain ⟨ht',hq',_⟩ := R.standard_at hj' ht hQ (by omega)
  have he := tail_at_standard hB ht' (P := ⟨m.row,m.middle,δ⟩) hδ hpass hq'
  apply R.later C hj' ht hk hi hQ hK he hqb hqe (by omega) (.inl rfl)
    (fun _ => hd) _ (by simp)
  intro _ hrow
  have hc := R.plain.mp hrow
  have hδ₀ : δ = 0 := by rw [hshift (by rw [hrow];decide),(P.plain_pivot R.sender hc).1,sub_self]
  simpa only [hδ₀,add_zero] using htest (by rw [hrow];decide)

theorem middle_state (C : P.Completion B) {j : ℕ}
    (ht : t = P.pivot f v s + (j:ℤ)*N) (hk : k = P.pivot f v s+a+(j:ℤ)*N)
    (hi : P.Insert f v (P.pivot f v s) (P.pivot f v s+a) j)
    (hQ : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q)
    (hK : MarkerSearch.FirstAfter {i | f i ≠ v i} k q)
    (hqe : q < e) (hmid : m.middle = true)
    (hlo : 65*P.E.scale.restartLength ≤ 100*(q-t))
    (hhi : q-t < P.E.scale.upper ((q-t)%P.E.scale.modulus))
    (he : P.E.scale.unmarkedEnd t q = some b) :
    P.run.state f e x b = P.deliver B m f v k t b .middle := by
  have hB : P.E.Bounds := P.geometry.bounds
  have hπ := hB.width_pos
  have hsize := R.windows.size
  have hu := upper_lt hB (q-t)
  have hqb : q < b := by
    have hr : 0 ≤ P.E.scale.roundState (q-t) := Int.emod_nonneg _ hπ.ne'
    simp only [Scale.unmarkedEnd,ite_eq_left hhi] at he
    split at he <;> obtain rfl := Option.some.inj he <;> omega
  by_cases hj : j = 0
  · subst j
    simp only [Nat.cast_zero,zero_mul,add_zero] at ht hk
    subst t k
    have hw : AgreesOn f v (P.point f v s) (P.pivot f v s+a) := by
      simpa only [point,Nat.zero_mul,Nat.cast_zero,add_zero] using hi.pure
    have hstop : q < P.pivot f v s+P.E.scale.stop := by unfold Scale.stop;omega
    exact R.initial_middle C hmid hQ hK rfl hqb
      (initial_middle_end R.sender hmid hQ hstop he) hlo hhi hw
  have hj' := Nat.pos_of_ne_zero hj
  obtain ⟨ht',hq',_⟩ := R.standard_at hj' ht hQ (by omega)
  exact R.later C hj' ht hk hi hQ hK (middle_at_standard ht' hB hq' hhi he) hqb hqe hlo
    (.inr rfl) (by simp) (by simp) (fun _ => hhi)

end StarHeight.EarlyPlan.Program.Path
