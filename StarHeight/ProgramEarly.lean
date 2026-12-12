module

public import StarHeight.Program

/-! A successful early receiver consumes a true episode, leaves no term
pending and returns the state computed by the canonical run. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program
open OAI.GeneralizedStarHeight WordIntervals SplitMetadata ObservedInner
open EpisodeTuple EpisodeTerminal EarlyState EarlyEnds DeepTracking DeepStop
open scoped Classical

variable {α W M : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N : ℕ}
  (P : Program α W M g K r d N) {f : ℤ → α} {s k t u e : ℤ}

def pair (f : ℤ → α) (s k t : ℤ) :=
  P.S.potential P.A f (P.middle f) s k t

theorem near (hp : P.pair f s k t) : |t-s| ≤ P.S.H := by
  have h := P.S.diameter _ hp.1 _ (P.S.accepts_offset P.A f hp.2.1)
  rwa [show k-s-(k-t)=t-s by ring] at h

theorem overlap (h : |t-s| ≤ P.S.H) :
    (P.E.searches.d:ℤ)^2 ≤ P.E.searches.K - |P.E.center s - P.E.center t| := by
  rw [show P.E.center s - P.E.center t = -(t-s) by unfold Parameters.center;ring,abs_neg]
  exact le_sub_iff_add_le.mpr ((add_le_add_right h _).trans P.geometry.overlap)

theorem no_target (hp : P.pair f s k t) (e u q : ℤ) : ¬ P.targets f e s u q := by
  rintro ⟨⟨hr,hh,hc,_⟩,v,hv,hq,⟨j,hj,hu⟩,hlo,_⟩
  have hs : ¬P.S.eligible P.A f s := by
    rintro (h|h)
    · exact hh h
    · exact Bool.false_ne_true (hr.symm.trans h.1.1.1)
  have ht : P.S.candidate P.A f t :=
    (P.S.no_contact_pair P.A f hp.2.1 hp.1 hs hc).selected.passes.eligible
  have hsec : Secondary P.E f t := ht.1
  obtain ⟨v',q',b,_,hv',hq',hb,_,_⟩ := secondary_anchor (A := P.E) P.geometry.sweep hsec
  have hd := P.near hp
  obtain ⟨rfl,rfl⟩ := P.E.mismatch_common_seed hv hv' (P.overlap hd) hq hq'
  have hB : P.E.Bounds := P.geometry.bounds
  have hu' := DeepKeep.regular_distance_upper hB hb
  have hmin := (DeepActual.upper_ge_minimum hB _).trans hlo
  have hnorm := hB.normalization v s
  have hnorm' := hB.normalization v t
  have hN : P.E.scale.restartLength = N := P.length
  have hlong : 11*P.E.scale.width < P.E.scale.restartLength := P.long
  have hπ := hB.width_pos
  have hn : P.S.H + P.E.normalizationBound ≤ P.E.scale.width := P.geometry.near
  have hj' : (N:ℤ) ≤ (j:ℤ)*N := by exact_mod_cast Nat.le_mul_of_pos_left _ hj
  have := abs_le.mp hd
  omega

theorem pair_clear (hs : P.run.Reach f s) (h : P.clear f e s)
    (hp : P.pair f s k t) : P.clear f e (P.run.next f s) := by
  apply Delayed.next_clear f _ hs h
  intro u _
  have : ¬ ∃ q, P.targets f e s u q := fun ⟨q,hq⟩ => P.no_target hp e u q hq
  rw [post,dite_eq_right this]

theorem pair_end (hs : SkippedAt P.E f s) (hp : P.pair f s k t) :
    P.run.next f s = (P.E.evaluate f t).ending :=
  P.S.same_end P.A P.geometry hs hp.1 hp.2.1

/-- Replacing the early product by an arbitrary left multiple transports
the input through the inserted blocks. -/
def FrameLaw (f : ℤ → α) (s : ℤ) : Prop :=
  ∀ m x, (P.F f s).apply (m * product P.T f s (s+P.I)) x =
    P.act (piece f s (P.run.next f s)) (EarlyState.L m x)

theorem slot_index {i : Slot M g K r} {a : Key M g}
    (h : P.S.hasKey a (P.layout.position i)) : P.layout.index i = a.j := by
  rw [P.placed i] at h
  obtain ⟨_,h⟩ := h
  rw [P.S.label_pos] at h
  rw [P.interval,←h]

theorem early_state {n : ℕ} (hs : P.run.Reach f s) (hr : P.run.record f s = none)
    (hb : Record.LinearBlocks P.T f (N := N) P.run e s n)
    (i : Slot M g K r) (hfeas : i ∈ Record.feasible f P.layout s n)
    (he : u = s+(n:ℤ)*N) (hk : k = u+P.layout.position i)
    (hc : P.clear f e u) (hlaw : P.FrameLaw f u)
    {a a' : Key M g} (ha : P.S.hasKey a (k-u)) (ha' : P.S.hasKey a' (k-t))
    (hp : P.pair f u k t)
    (hpre : Prefix P.T P.β a f (fun j => s+P.layout.boundary j))
    (hsuf : Suffix P.T a' f (fun j => t+P.layout.boundary j) (P.F f t).psi)
    (x : Space M) (hx : P.run.state f e x s = a.input) :
    P.run.state f e x (P.run.next f u) = (P.F f t).tail a'.output := by
  obtain ⟨hu,heff,hact⟩ := Record.cross_effective P.T f P.layout P.run e rfl hs hr hb i hfeas
  have hj := P.slot_index (i := i) (a := a) (by simpa only [hk,add_sub_cancel_left] using ha)
  rw [hj] at heff
  subst u
  have hpair := P.S.pair_update P.A f (P.middle f) (P.F f) P.β P.T P.layout.boundary
    (s := s) (len := (n:ℤ)*N) ha ha' hp hpre hsuf
  dsimp only at hpair
  rw [P.update hu hc,hact,hx,localTerm,tuple,heff]
  have hlen : 0 ≤ (n:ℤ)*N := by positivity
  have hd : 0 ≤ P.I := by
    have hh := P.layout.sorted (Fin.zero_le (Fin.last g))
    rwa [P.layout.start] at hh
  rw [extendedTuple_product _ _ _ P.layout.sorted _ _ hlen,P.layout.start,add_zero,← show P.I = P.layout.boundary (Fin.last g) from rfl] at hpair
  rw [product_append P.T f (show s ≤ s+(n:ℤ)*N by omega)
    (show s+(n:ℤ)*N ≤ s+(n:ℤ)*N+P.I by omega),hlaw _ _] at hpair
  exact hpair

end StarHeight.EarlyPlan.Program
