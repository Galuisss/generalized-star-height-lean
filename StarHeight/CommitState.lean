module

public import StarHeight.TailState
public import StarHeight.DeepRequired

/-! State correctness for all five terminal rules, including arbitrary
numbers of intervening blocks. -/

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

theorem shift_size :
    P.pivot f v s - P.E.normalize v s ≤ P.E.scale.width ∧
    (m.row = .marked → P.E.normalize v s-4*P.E.scale.width ≤ P.pivot f v s) := by
  rw [R.row]
  exact DeepPhysical.sender_base_offset_bounds P.geometry.bounds R.sender (fun u hu =>
    (add_le_add_left (P.contactOrigin_spec hu).2.1 _).trans P.geometry.near)

theorem tail_visible {j : ℕ} (ht : t = P.pivot f v s+(j:ℤ)*N)
    (hpass : TailTest P.E.scale ⟨m.row,m.middle,δ⟩ (q-t))
    (hd : δ ≤ P.E.scale.width) {l u : ℤ}
    (hc : P.S.contact P.A f s = some (l,u)) :
    P.E.center u ≤ q ∧ ∀ y, P.E.η f u = some y → y+P.E.auxiliary ≤ q := by
  have hB : P.E.Bounds := P.geometry.bounds
  have hπ := hB.width_pos
  have hco : P.contactOrigin f s = some u := by rw [contactOrigin,hc];rfl
  have hnear := (P.contactOrigin_spec hco).2.1
  have hspan : P.S.H + P.E.normalizationBound ≤ P.E.scale.width := P.geometry.near
  have hN := R.windows.size
  have hu := hB.bound_nonneg
  have hδ := abs_le.mp hnear
  have hbase : s-5*P.E.scale.width ≤ P.pivot f v s := (sender_base_range hB R.sender).1
  have hpos : 0 ≤ (j:ℤ)*N := by positivity
  have hmark (hm : m.row = .marked) : P.E.scale.restartLength-19*P.E.scale.width ≤ q-t := by
    simpa only [TailTest,hm] using hpass
  constructor
  · have := R.center_bound
    have heq : P.E.center u = P.E.center s+(u-s) := by unfold center;ring
    by_cases hm : m.row = .marked
    · have := hmark hm;omega
    have hl : P.E.scale.upper ((q-t+δ)%P.E.scale.modulus) ≤ q-t+δ := by
      cases he : m.row <;> simp_all only [TailTest,not_true_eq_false,reduceCtorEq]
    have := (upper_ge_minimum hB _).trans hl
    omega
  · intro y hy
    have hm : m.row = .marked := by rw [R.row,hco,data_marked _ hy]
    have hq := hmark hm
    have hbase' := R.shift_size.2 hm
    have hlo := (hB.normalization v s).1
    have haux : y+P.E.auxiliary+P.E.adjustLength ≤
        s-P.E.normalizationBound+P.E.scale.restartLength-23*P.E.scale.width :=
      (Scheme.MatchBounds.space P.S P.A P.geometry (f := f) hnear hy).2
    omega

set_option maxHeartbeats 900000 in
theorem commit (C : P.Completion B) {j : ℕ}
    (ht : t = P.pivot f v s+(j:ℤ)*N) (hk : k = P.pivot f v s+a+(j:ℤ)*N)
    (hi : P.Insert f v (P.pivot f v s) (P.pivot f v s+a) j)
    (hpre : AgreesOn f v (P.E.center s) k)
    (hshift : m.row ≠ .marked → δ = P.pivot f v s - P.E.normalize v s)
    (hδ : δ ≤ P.E.scale.width)
    {G available : ℤ} {next : ℤ → Prop} {kind : Kind}
    (hstop : Stops P.E f ⟨m.row,m.middle,δ⟩ t G available next
      (mismatch f v k available) kind b)
    (hsize : available ≤ e)
    (hrecord : kind = .absorb → P.moveRecord m f v k (t+N) = P.run.record f (t+N)) :
    P.run.state f e x b = P.deliver B m f v k t b kind := by
  have hN : P.E.scale.restartLength = N := P.length
  have hcen : P.E.center s ≤ k := by
    have h₀ := R.margin
    have h₁ : P.point f v s ≤ P.pivot f v s+a := hi.fits
    have h₂ : 0 ≤ (j:ℤ)*N := by positivity
    omega
  cases hm : mismatch f v k available with
  | none =>
    rw [hm] at hstop
    cases hstop with
    | endOfWord hz =>
      have heq : b=t+N := by omega
      have ha := first_mismatch_before hm
      have hwhole : AgreesOn f v (P.E.center s) b := by
        intro i hi hi'
        rcases lt_or_ge i k with h|h
        · exact hpre i hi h
        exact ha i h hi'
      subst b
      exact R.full_stop ht hk hi hwhole hsize (.inl rfl)
  | some q =>
    obtain ⟨hK,hlt⟩ := mismatch_found hm
    have hqe := hlt.trans_le hsize
    have hQ : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q := by
      refine ⟨hK.1,hcen.trans hK.2.1,?_⟩
      intro i hi hi'
      rcases lt_or_ge i k with h|h
      · exact (hi (hpre i hi' h)).elim
      exact hK.2.2 i hi h
    rw [hm] at hstop
    cases hstop with
    | tail hr hp =>
      exact R.tail_state C ht hk hi hQ hK hqe hr hp hshift hδ R.shift_size.2
        (fun _ _ hc => (R.tail_visible ht hp hδ hc).1)
        (fun _ _ _ hc => (R.tail_visible ht hp hδ hc).2 _)
    | middle flag hr hbefore he =>
      exact R.middle_state C ht hk hi hQ hK hqe flag hr hbefore he
    | absorb hlo _ _ _ _ =>
      rw [hN]
      exact R.absorb ht hk hi hQ hK (by omega) hqe rfl (hrecord rfl)
    | nextSender hlo _ _ _ =>
      rw [hN]
      exact R.full_stop ht hk hi (fun i h h' => agrees_before_first hQ _ h (by omega))
        (by omega) (.inr rfl)

end StarHeight.EarlyPlan.Program.Path
