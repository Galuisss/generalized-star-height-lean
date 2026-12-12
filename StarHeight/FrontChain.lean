module

public import StarHeight.FrontPath

/-! An arbitrary list of complete legal padding blocks has a small prefix.
Once an offset is displaced it stays on one and the same large template. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program.FrontLaw
open OAI.GeneralizedStarHeight LocalMarkers WordIntervals
open EpisodeTerminal DeepTracking DeepCross DeepHead FrontVeto DeepStop DeepPads
open scoped Classical Computability

variable {α W M : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N : ℕ}
  {P : Program α W M g K r d N} {legal allow} {G D n : ℤ}
  (H : P.FrontLaw legal allow G D n)
  {f v u : ℤ → α} {s t k l p z b e : ℤ}

include H

theorem block_room : G ≤ N := by
  have hπ := H.arithmetic.bounds.width_pos
  have hN : P.E.scale.restartLength = N := P.length
  have h := H.short
  unfold EpisodeEndpoint.Scale.stop at h
  omega

theorem more_large (ht : Displaced P legal f v p t k n) (hs : t+H.headSize ≤ k)
    (hskip : SkippedAt P.E f t) (hu : ShortPeriod P.E.searches.d u)
    (hl : legal u k) (ha : AgreesOn f u k (k+N)) :
    Displaced P legal f v p (t+N) (k+N) n := by
  have hroom := H.room.trans H.block_room
  obtain rfl := H.large_match ht hskip hu hl (fun i hi hi' =>
    ha _ hi (hi'.trans_le (add_le_add_right hroom k)))
  have hpos := P.layout.block
  have hp := H.offset _ ht.offset
  have hπ := H.arithmetic.bounds.width_pos
  have hN : P.E.scale.restartLength = N := P.length
  have hU := H.arithmetic.bounds.bound_le_width
  have hm := ht.moved
  have h₀ : k ≤ t+N := by
    have hfit := H.short
    have hh := H.head_end t
    have hb := H.headBound
    have hi := H.ordinary t
    unfold EpisodeEndpoint.Scale.stop at hfit
    omega
  have hNext := ht.standard.full_restart (by
    intro i hi hi'
    unfold EpisodeEndpoint.Scale.stop at hi'
    rcases lt_or_ge i k with h|h
    · exact ht.pure _ hi h
    exact ha _ h (by omega))
  have hr : P.run.Reach f (t+N) :=
    Boundaries.advance ht.reach (.inl hNext.1) (hNext.2.2.trans (congrArg (t+·) hN)) (by omega)
  have hlb := H.arithmetic.center (t+N)
  have hub := H.head_end (t+N)
  have hlo := ht.lower
  refine ⟨ht.offset,ht.period,ht.large,H.next _ _ hu hl,hr,?_,by omega,by omega,
    ⟨by omega,by omega⟩,?_,fun i hi hi' => ha _ (by omega) hi'⟩
  · exact H.full _ _ _ hu (H.standard _ hu _ ht.standard.normalized)
      (fun i hi hi' => ha _ (by omega) (by omega))
  · rw [show k+N-p-(t+N)=k-p-t by ring];exact ht.clock

def Trail (H : P.FrontLaw legal allow G D n) (f : ℤ → α) (s p : ℤ) (j : ℕ) : Prop :=
  let k := s+p+(j:ℤ)*N
  (P.run.Reach f (s+(j:ℤ)*N) ∧ P.SmallChain f s (s+p) k) ∨
    ∃ v t, Displaced P legal f v p t k n ∧ t+H.headSize ≤ k

theorem trace (hword : P.run.Reach f e) (hs : P.run.Reach f s) (hp : p ∈ P.S.positions)
    (j : ℕ) (hpad : AtBlocks P.E.searches.d N legal f (s+p) j) (hsize : s+p+(j:ℤ)*N ≤ e) :
    H.Trail f s p j := by
  induction j with
  | zero =>
    left
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact ⟨hs,0,by simp,fun _ _ a => Fin.elim0 a⟩
  | succ j ih =>
    let t := s+(j:ℤ)*N
    let k := s+p+(j:ℤ)*N
    have hk : k = t+p := by unfold k t;ring
    have hn : s+p+(j.succ:ℤ)*N = k+N := by unfold k;push_cast;ring
    rw [hn] at hsize
    have hpos := P.layout.block
    have hw : piece f k (k+N) ∈ padding P.E.searches.d N legal := by
      have hl := hpad j (Nat.lt_succ_self j)
      rwa [hn] at hl
    obtain ⟨v,hv,hl,ha⟩ := (mem_padding_piece H.covariant (by omega : k+N-k=(N:ℤ))).mp hw
    have h₁ := H.offset _ hp
    have hspan := H.span
    have hlt : k < e := by omega
    have hlt' : s+p+(j:ℤ)*N ≤ e := hlt.le
    rcases ih (fun m hm => hpad m (by omega)) hlt' with ⟨hb,hch⟩|⟨w,u,hu,hhead⟩
    · change P.run.Reach f t at hb
      by_cases hshort : ShortPeriod d v
      · left
        obtain ⟨a,ha₀,ha₁,hper⟩ := hshort
        have hsu : EpisodeTuple.SmallPeriodic d f (t+p) (t+N) := by
          rw [←hk]
          exact ⟨v,a,ha₀,ha₁,hper,fun i hi hi' => ha _ hi (by omega)⟩
        have hbridge := (P.small_step H.small hp hsu).1
        have he : s+(j.succ:ℤ)*N = t+N := by unfold t;push_cast;ring
        refine ⟨he.symm ▸ (show P.run.Reach f (t+N) from
          Boundaries.advance hb (.inl hbridge.1) hbridge.2.1 (by omega)),j+1,rfl,?_⟩
        intro i hi
        obtain ⟨m,hm,hfe⟩ := hch
        have hmj : m = j := by
          have eq : (j:ℤ)*N = (m:ℤ)*N := add_left_cancel hm
          exact_mod_cast (mul_right_cancel₀ (by positivity : (N:ℤ) ≠ 0) eq).symm
        subst m
        rw [Record.feasible_succ]
        refine ⟨hfe i hi,fun z => ?_⟩
        have hz : z.val = 0 := by omega
        simp only [hz,Nat.cast_zero,zero_mul,add_zero,zero_add,Nat.cast_one,one_mul,
          hi,add_sub_cancel_left,show s+(j:ℤ)*N+p=k by omega]
        exact ⟨v,a,ha₀,ha₁,hper,ha⟩
      · right
        change legal v k at hl
        rw [hk] at hl ha
        have hh := H.displaced v t p hp hv hshort hl
        have hs := H.head f v t p hp hv hl (fun i hi hi' =>
          ha _ hi (hi'.trans_le (add_le_add_right H.block_room _)))
        have ht := H.step_large (s := t) hb hp rfl hh (H.after_span _ _ _ hp hv hshort hl)
          hv hshort hl hs (by
            intro i hi hi'
            have := H.ordinary t
            omega) ha
        rw [hn,hk]
        exact ⟨v,_,ht,by omega⟩
    · right
      have hl' : u < e := by
        have h := hu.before
        have h₀ := (H.arithmetic.center u).1
        exact lt_of_le_of_lt (h₀.trans h) hlt
      have hskip := Boundaries.next_skipped H.arithmetic.bounds H.arithmetic.length hword hu.reach hl'
      have ht := H.more_large hu hhead hskip hv hl ha
      rw [hn]
      exact ⟨w,_,ht,by change u+H.headSize ≤ k at hhead;omega⟩

end StarHeight.EarlyPlan.Program.FrontLaw
