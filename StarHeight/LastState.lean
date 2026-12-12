module

public import StarHeight.MiddleState

/-! A tail or middle stop after a positive number of padding blocks
uses the actual standard episode and the same translated common point. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program.Path
open OAI.GeneralizedStarHeight LocalMarkers WordIntervals
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint EarlyState
open DeepStop DeepHead DeepCross DeepTracking
open scoped Classical

variable {α W M X : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N h : ℕ}
  {P : Program α W M g K r d N} {B : Mail α W M X g K r d N h P}
  {m : Message M X g K r h} {f v : ℤ → α} {s a e t q k b : ℤ} {x : Space M}
  {kind : DeepStop.Kind} (R : P.Path B m f v s a e x)

include R

theorem last_action (C : P.Completion B)
    (hstd : StandardHead P.E f v t) (ht : P.run.Reach f t) (hte : t < e)
    (hQ : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center t) q)
    (hK : MarkerSearch.FirstAfter {i | f i ≠ v i} k q)
    (ha : AgreesOn f v t q) (hb : P.run.next f t = b) (hqb : q < b)
    (hlo : 65*P.E.scale.restartLength ≤ 100*(q-t))
    (hkind : kind = .tail ∨ kind = .middle)
    (htail : kind = .tail → P.E.scale.restartLength-22*P.E.scale.width ≤ q-t)
    (hplain : kind = .tail → m.row = .plain → P.E.scale.upper ((q-t)%P.E.scale.modulus) ≤ q-t)
    (hmiddle : kind = .middle → q-t < P.E.scale.upper ((q-t)%P.E.scale.modulus)) :
    P.localTerm f t (P.run.record f t) = 0 ∧
    ∀ y, P.act (piece f t b) y =
      L (product P.T f (t+40*P.E.scale.width) b)
        (shear (P.endShear B m f v k t b kind) (L (product P.T f t (t+40*P.E.scale.width)) y)) := by
  have hh := P.no_contact_at_standard hstd
  have hskip : SkippedAt P.E f t := Boundaries.next_skipped P.geometry.bounds P.long R.actual.parsed ht hte
  have hq : mismatch f v k b = some q := MarkerSearch.search_some.mpr ⟨hK,by omega⟩
  have hB : P.E.Bounds := P.geometry.bounds
  have hπ := hB.width_pos
  have hsize := R.windows.size
  have h₀ := R.windows.gap 0 R.windows.zero
  by_cases he : q-t < P.E.scale.upper ((q-t)%P.E.scale.modulus)
  · have hnear : Near P.E v P.Δ t := ⟨0,R.windows.zero,by simpa using hstd.normalized⟩
    obtain ⟨hm,hd⟩ := P.middle_of_threshold hskip hstd.no_marker hstd.seed hnear hQ
      (by rwa [hstd.normalized]) (by rwa [hstd.normalized]) (fun i hi hi' => ha _ (by omega) hi')
    have htrue : P.endShear B m f v k t b kind = B.completed f v t q := by
      have hupper := upper_lt hB (q-t)
      have hstop : q-t < P.E.scale.stop := by unfold Scale.stop;omega
      rw [endShear,hq]
      rcases hkind with h|h
      · have hne : m.row ≠ .plain := fun hm => (not_le.mpr he) (hplain h hm)
        exact ite_eq_left (.inr ⟨hne,htail h,hstop⟩)
      exact ite_eq_left (.inl h)
    refine ⟨P.shift_middle hm hstd.good hh _,fun y => ?_⟩
    have hact := C.regular f v t q (R.actual.frame _ ht hte) hm hstd.good hh hstd.seed hd y
    dsimp only at hact
    rw [hstd.normalized,hb] at hact
    rwa [htrue]
  · have hkind' : kind = .tail := hkind.resolve_right (mt hmiddle he)
    have hr := P.late_restart hstd.no_marker hstd.seed hQ (by rw [hstd.normalized]; exact le_of_not_gt he)
    have hz := C.zero f v t q hstd ha hQ hlo hr
    have hfalse : P.endShear B m f v k t b kind = 0 := by simp [endShear,hq,hz]
    have hlin := R.actual.plain _ ht hte hr hstd.good hh
    rw [hb] at hlin
    refine ⟨P.late_standard_zero hstd hQ hsize (htail hkind') R.windows.gap R.windows.zero ha hskip _,?_⟩
    have hid (x : Space M) : shear 0 x = x := by simp
    intro y
    rw [P.act_linear hlin,hfalse,hid,L_append,←product_append P.T f (by omega) (by omega)]

theorem later (C : P.Completion B) {j : ℕ} (hj : 0 < j)
    (ht : t = P.pivot f v s + (j:ℤ)*N) (hk : k = P.pivot f v s+a+(j:ℤ)*N)
    (hi : P.Insert f v (P.pivot f v s) (P.pivot f v s+a) j)
    (hQ : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q)
    (hK : MarkerSearch.FirstAfter {i | f i ≠ v i} k q)
    (hb : P.run.next f t = b) (hqb : q < b) (hqe : q < e)
    (hlo : 65*P.E.scale.restartLength ≤ 100*(q-t))
    (hkind : kind = .tail ∨ kind = .middle)
    (htail : kind = .tail → P.E.scale.restartLength-22*P.E.scale.width ≤ q-t)
    (hplain : kind = .tail → m.row = .plain → P.E.scale.upper ((q-t)%P.E.scale.modulus) ≤ q-t)
    (hmiddle : kind = .middle → q-t < P.E.scale.upper ((q-t)%P.E.scale.modulus)) :
    P.run.state f e x b = P.deliver B m f v k t b kind := by
  have hB : P.E.Bounds := P.geometry.bounds
  have hπ := hB.width_pos
  have hsize := R.windows.size
  have htq : t+40*P.E.scale.width ≤ q := by omega
  have hte : t < e := by omega
  have hp : AgreesOn f v (P.E.center s) t :=
    fun i hi hi' => agrees_before_first hQ _ hi (by omega)
  obtain ⟨hreach,hx⟩ := R.full hj ht hp hte.le
  obtain ⟨hstd,hQ',ha⟩ := R.standard_at hj ht hQ htq
  obtain ⟨hzero,hact⟩ := R.last_action C hstd hreach hte hQ' hK ha hb hqb hlo hkind htail hplain hmiddle
  have hd := R.received hj ht hp hQ hK hqe (by omega) (b := b)
    (fun hl hu => hb.symm.trans (R.standard_end hj ht hQ hl hu))
  have hstep := P.run.state_step f e x hreach
  change P.run.state f e x (P.run.next f t) = P.act (piece f t (P.run.next f t))
    (P.run.state f e x t) + (P.localTerm f t (P.run.record f t) +
      Delayed.sum P.E f (P.post f e (P.run.record f)) t) at hstep
  have hleft : P.point f v s ≤ t := (R.ge j hj).trans_eq ht.symm
  have hkb := hK.2.1.trans hqb.le
  have htr := hi.transport (b := b) (by push_cast;omega) m.state (P.endShear B m f v k t b kind)
  dsimp only at htr
  rw [show P.pivot f v s + ((j*N:ℕ):ℤ) = t by push_cast;omega,
    show P.pivot f v s+a+((j*N:ℕ):ℤ)=k by push_cast;omega] at htr
  rw [hb,hx,hzero,zero_add,hd,hact,L_append,←product_append P.T f hleft (by omega)] at hstep
  unfold point at hstep
  rw [htr] at hstep
  rcases hkind with rfl|rfl <;> exact hstep

end StarHeight.EarlyPlan.Program.Path
