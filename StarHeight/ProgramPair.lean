module

public import StarHeight.ProgramBridge

/-! Canonical computation for an early transmission of arbitrary length. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program
open OAI.GeneralizedStarHeight WordIntervals SplitMetadata ObservedInner
open EpisodeTuple EpisodeTerminal EarlyState EarlyEnds DeepTracking DeepStop
open scoped Classical

variable {α W M : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N : ℕ}
  (P : Program α W M g K r d N) {f : ℤ → α} {s k t u e : ℤ}

def PlainLaw (f : ℤ → α) (s : ℤ) : Prop :=
  (P.E.evaluate f s).regular = false → ¬P.E.headFault f s → P.S.contact P.A f s = none →
    P.shift (piece f s (P.run.next f s)) = 0

theorem act_linear {s t : ℤ} (h : P.shift (piece f s t) = 0) (x : Space M) :
    P.act (piece f s t) x = L (product P.T f s t) x := by
  rw [act,h]
  rfl

theorem cross (H : P.SmallWindows)
    (hplain : ∀ t, P.run.Reach f t → t < e → P.PlainLaw f t)
    (hs : P.run.Reach f s) (hc : P.clear f e s)
    (i : Slot M g K r) {n : ℕ} (hp : i ∈ Record.feasible f P.layout s n)
    (he : s+(n:ℤ)*N ≤ e) :
    P.run.Reach f (s+(n:ℤ)*N) ∧ P.clear f e (s+(n:ℤ)*N) ∧
    Record.LinearBlocks P.T f (N := N) P.run e s n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact ⟨hs,hc,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    let t := s+(n:ℤ)*N
    have ht : s+((n.succ:ℕ):ℤ)*N = t+N := by unfold t;push_cast;ring
    rw [ht] at he ⊢
    have hN := P.layout.block
    have hlt : t < e := by omega
    obtain ⟨hp',hstep⟩ := (Record.feasible_succ f P.layout s n).le hp
    obtain ⟨hb,hc',hblocks⟩ := ih hp' hlt.le
    obtain ⟨hbridge,hh,hct,hzero⟩ := P.small_step H (P.S.mem i) (P.feasible_suffix hstep)
    have hend : P.run.next f t = t+N := hbridge.2.1
    have hn : P.run.Reach f (t+N) :=
      Boundaries.advance hb (.inl hbridge.1) hend (by omega)
    have hclear := P.clear_step hb hc' (fun h => h.2.2.2 hbridge)
    have hlin := hplain t hb hlt hbridge.1 hh hct
    rw [show s+(n:ℤ)*N = t from rfl,hend] at hclear
    refine ⟨hn,hclear,?_⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl
    · exact hblocks j hj
    refine ⟨hend,.inl hbridge.1,fun x => ?_⟩
    have hx := P.update hb hc' x
    rw [hzero,add_zero,P.act_linear hlin,show s+(j:ℤ)*N = t from rfl,hend] at hx
    exact hx

theorem early_result (H : P.SmallWindows)
    (hplain : ∀ t, P.run.Reach f t → t < e → P.PlainLaw f t)
    (hframe : ∀ t, P.run.Reach f t → t < e → P.FrameLaw f t)
    (hword : P.run.Reach f e) (hs : P.run.Reach f s) (hc : P.clear f e s)
    (hr : P.run.record f s = none) (i : Slot M g K r)
    {n : ℕ} (hfeas : i ∈ Record.feasible f P.layout s n)
    (he : u = s+(n:ℤ)*N) (hk : k = u+P.layout.position i) (hu : u < e)
    {a a' : Key M g} (ha : P.S.hasKey a (k-u)) (ha' : P.S.hasKey a' (k-t))
    (hp : P.pair f u k t)
    (hpre : Prefix P.T P.β a f (fun j => s+P.layout.boundary j))
    (hsuf : Suffix P.T a' f (fun j => t+P.layout.boundary j) (P.F f t).psi)
    (x : Space M) (hx : P.run.state f e x s = a.input) :
    let b := (P.E.evaluate f t).ending
    P.run.Reach f b ∧ b ≤ e ∧ P.clear f e b ∧ P.run.record f b = none ∧
      P.run.state f e x b = (P.F f t).tail a'.output := by
  subst u
  obtain ⟨hb,hcl,hbks⟩ := P.cross H hplain hs hc i hfeas hu.le
  have hskip : SkippedAt P.E f (s+(n:ℤ)*N) :=
    Boundaries.next_skipped P.geometry.bounds P.long hword hb hu
  have hb' := P.pair_end hskip hp
  have hreach := Boundaries.step hb hskip (P.run.positive f _)
  have hle := Boundaries.next_fits P.geometry.bounds P.long hword hb hu
  dsimp only
  rw [←hb']
  exact ⟨hreach,hle,P.pair_clear hb hcl hp,P.record_reset H hb hp,
    P.early_state hs hr hbks i hfeas rfl hk hcl (hframe _ hb hu) ha ha' hp hpre hsuf x hx⟩

end StarHeight.EarlyPlan.Program
