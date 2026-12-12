module

public import StarHeight.EarlyPhysical

/-! Sections 7–11, the two early transmission obligations as language
membership statements. The padding hypothesis is discharged by §10. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers ObservedInner
open EpisodeTerminal EarlyState EarlyEnds DeepStop DeepTracking
open scoped Classical Computability

variable {α W M : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N : ℕ}
  (P : Program α W M g K r d N) (allow : (ℤ → α) → ℤ → ℤ → Prop)
  {f : ℤ → α} {s k l b e : ℤ} {x y : Space M}

def CanFinish (f : ℤ → α) (s : ℤ) :=
  P.S.eligible P.A f s ∧ ¬ P.middle f s

structure RegularRun (f : ℤ → α) (e : ℤ) : Prop where
  parsed : P.run.Reach f e
  plain : ∀ t, P.run.Reach f t → t < e → P.PlainLaw f t
  frame : ∀ t, P.run.Reach f t → t < e → P.FrameLaw f t

def rejected (f : ℤ → α) (s p : ℤ) : Prop := ¬ allow f (s+p) (P.E.evaluate f s).ending

structure EarlyLaw : Prop where
  positive : 0 < d
  small : P.SmallWindows
  read : P.ReadLaw allow
  table : ∀ ψ, ShiftTableProperty g (ObservedInner.table ψ) (P.β ψ)
  count : ∀ f s, (P.S.rivals P.A f s).card ≤ K
  witness : ∀ f s, P.A.headFault f s → ∃ i, (P.S.band i).Hit f s
  gap : ∀ i, 5*P.S.H+1 < (P.S.band i).d
  reject : ∀ f s, P.CanFinish f s → ∀ a Q, (∀ p ∈ Q, P.S.hasKey a p) →
    (Finset.filter (P.rejected allow f s) Q).card ≤ K

theorem sender_at (hsk : s ≤ k) (h : piece f s k ∈ P.send x) : P.Sends f s k x := by
  have hh := h.2.2 f s (realizes_segment f s (k-s).toNat)
  rwa [length_piece hsk,add_sub_cancel] at hh

theorem receiver_at (hlb : l ≤ b) (h : piece f l b ∈ P.receive allow y) :
    P.Takes allow f l b y := by
  have hh := h.2 f l (realizes_segment f l (b-l).toNat)
  rwa [length_piece hlb,add_sub_cancel] at hh

/-- Physical padding staying on small templates at the original slot. -/
def SmallChain (f : ℤ → α) (s k l : ℤ) : Prop :=
  ∃ n : ℕ, l = k+(n:ℤ)*N ∧ ∀ i, P.layout.position i = k-s →
    i ∈ Record.feasible f P.layout s n

theorem early_sound (H : P.EarlyLaw allow) (B : P.RegularRun f e)
    (hs : P.run.Reach f s) (hc : P.clear f e s) (hr : P.run.record f s = none)
    (hsk : s ≤ k) (hlb : l ≤ b) (hbe : b ≤ e)
    (hpre : piece f s k ∈ P.send (P.run.state f e x s))
    (hp : P.SmallChain f s k l) (hsuf : piece f l b ∈ P.receive allow y) :
    P.run.Reach f b ∧ P.clear f e b ∧ P.run.record f b = none ∧ P.run.state f e x b = y := by
  obtain ⟨a,ha,hx,hp₁⟩ := P.sender_at hsk hpre
  obtain ⟨_,t,a',ha',hacc,hm,ht,hp₂,hy⟩ := P.receiver_at allow hlb hsuf
  obtain ⟨i,hi,_⟩ := P.slot_of_key ha
  obtain ⟨n,hl,hfeas⟩ := hp
  have hsize := (P.key_size H.positive ha).1
  have hd : l-(s+(n:ℤ)*N) = k-s := by omega
  have hpair : P.pair f (s+(n:ℤ)*N) l t := ⟨hd.symm ▸ ha.choose,hacc,hm⟩
  obtain ⟨hb,_,hcl,hrec,hst⟩ :=
    P.early_result H.small B.plain B.frame B.parsed hs hc hr i (hfeas i hi) rfl
      (by omega : l = s+(n:ℤ)*N+P.layout.position i) (by omega)
      (a := a) (hd.symm ▸ ha) ha' hpair hp₁ hp₂ x hx.symm
  rw [←ht]
  exact ⟨hb,hcl,hrec,hst.trans hy⟩

theorem early_available (H : P.EarlyLaw allow) (B : P.RegularRun f e)
    (hs : P.run.Reach f s) (hse : s < e) (hc : P.clear f e s) (hr : P.run.record f s = none)
    (h : P.CanFinish f s) (x : Space M) :
    let b := P.run.next f s
    P.run.Reach f b ∧ b ≤ e ∧ P.clear f e b ∧ P.run.record f b = none ∧
    ∃ k, s ≤ k ∧ k ≤ b ∧ piece f s k ∈ P.send (P.run.state f e x s) ∧
      piece f k b ∈ P.receive allow (P.run.state f e x b) := by
  let b := (P.E.evaluate f s).ending
  obtain ⟨p,a,ha,hrej,hpair,hx,hpre,hsuf,_⟩ :=
    P.S.cover_update P.A f (P.middle f) (P.F f) P.β P.T P.layout.boundary h.1 h.2
      (H.count f s) (H.witness f s) H.gap P.geometry.sweep
      P.geometry.overlap
      (P.rejected allow f s) (H.reject f s h) (P.run.state f e x s) H.table
  have hkey : P.S.hasKey a (s+p-s) := by rwa [add_sub_cancel_left]
  have hlen := P.key_size H.positive ha
  have hbefore := H.read.before f s
  have hkb : s+p ≤ b := by unfold b;omega
  have hchain : P.SmallChain f s (s+p) (s+p) := ⟨0,by simp,fun _ _ j => Fin.elim0 j⟩
  have hp : piece f s (s+p) ∈ P.send (P.run.state f e x s) :=
    P.send_word H.positive ⟨a,hkey,hx,hpre⟩
  have hq : piece f (s+p) b ∈ P.receive allow ((P.F f s).tail a.output) :=
    P.receive_word allow H.read ⟨not_not.mp hrej,s,a,hkey,hpair.2.1,h.2,rfl,hsuf,rfl⟩ hkb
  have hle : b ≤ e := Boundaries.next_fits P.geometry.bounds P.long B.parsed hs hse
  have ⟨hb,hcl,hrec,hst⟩ := P.early_sound allow H B hs hc hr (by omega) hkb hle hp hchain hq
  refine ⟨hb,hle,hcl,hrec,s+p,by omega,hkb,hp,?_⟩
  change piece f (s+p) b ∈ P.receive allow (P.run.state f e x b)
  rwa [hst]

end StarHeight.EarlyPlan.Program
