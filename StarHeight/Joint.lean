module

public import StarHeight.EarlyLanguage

/-! Early and deep transmissions share a padding language. A short prefix
promised at a deep join can only be followed by a deep sender. -/

@[expose] public section
namespace StarHeight.EarlyPlan
open OAI.GeneralizedStarHeight WordIntervals EarlyState
open scoped Classical Computability

abbrev Join (α M : Type*) (g K r : ℕ) := (Space M × Memory M g K r) × List α

namespace Program
variable {α W M : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N : ℕ}
  (P : Program α W M g K r d N) (allow : (ℤ → α) → ℤ → ℤ → Prop)
  (D : Transmission α (Space M) (Join α M g K r))

def single (x : Space M) : Join α M g K r := ((x,none),[])

def plain (j : Join α M g K r) := j.1.2 = none ∧ j.2 = []

def firstPart (j : Join α M g K r) : Language α :=
  {w | plain j ∧ w ∈ P.send j.1.1}

def secondPart (j : Join α M g K r) : Language α :=
  {w | plain j ∧ w ∈ P.receive allow j.1.1}

noncomputable def joint : Transmission α (Space M) (Join α M g K r) where
  start := single
  send j := P.firstPart j + D.send j
  receive j := P.secondPart allow j + D.receive j
  finish y := P.receive allow y + D.finish y
  padding := D.padding
  bound := max D.bound (max N (P.E.scale.restartLength+4*P.E.scale.width).toNat)
  send_size := by
    intro j w h
    rcases (Language.mem_add ..).mp h with h|h
    · exact h.2.2.1.trans ((le_max_left ..).trans (le_max_right ..))
    exact (D.send_size _ _ h).trans (le_max_left ..)
  receive_size := by
    intro j w h
    rcases (Language.mem_add ..).mp h with h|h
    · have hh : (w.length:ℤ) ≤ P.E.scale.restartLength+4*P.E.scale.width := h.2.1
      omega
    exact (D.receive_size _ _ h).trans (le_max_left ..)
  finish_size := by
    intro y w h
    rcases (Language.mem_add ..).mp h with h|h
    · have hh : (w.length:ℤ) ≤ P.E.scale.restartLength+4*P.E.scale.width := h.1
      omega
    exact (D.finish_size _ _ h).trans (le_max_left ..)
  pad_size := fun _ h => (D.pad_size _ h).trans (le_max_left ..)
  positive := by
    intro j h
    rcases (Language.mem_add ..).mp h with h|h
    · exact (Nat.lt_irrefl 0 h.2.1)
    exact D.positive _ h

def ready (f : ℤ → α) (e : ℤ) (x : Space M) (promise : ℤ → List α → Prop)
    (s : ℤ) (j : Join α M g K r) :=
  j.1.1 = P.run.state f e x s ∧ j.1.2 = P.run.record f s ∧
    P.clear f e s ∧ promise s j.2

def useEarly (f : ℤ → α) (s : ℤ) (j : Join α M g K r) :=
  plain j ∧ P.CanFinish f s

/-- The separation obligations concern actual cuts and the physical
padding between them. -/
structure Separation (f : ℤ → α) (e : ℤ) : Prop where
  small : ∀ s k l b x y, P.run.Reach f s → s ≤ k → k ≤ l → l ≤ b → b ≤ e →
    piece f s k ∈ P.send x → piece f k l ∈ D.padding∗ →
    piece f l b ∈ P.receive allow y → P.SmallChain f s k l
  from_deep : ∀ s k l b j y, P.run.Reach f s → s ≤ k → k ≤ l → l ≤ b → b ≤ e →
    piece f s k ∈ D.send j → piece f k l ∈ D.padding∗ →
    piece f l b ∈ P.receive allow y → False
  to_deep : ∀ s k l b x, P.run.Reach f s → s ≤ k → k ≤ l → l ≤ b → b ≤ e →
    piece f s k ∈ P.send x → piece f k l ∈ D.padding∗ →
    ((b = e ∧ ∃ y, piece f l b ∈ D.finish y) ∨
      ∃ j, piece f l b ∈ D.receive j ∧ ∃ p ∈ (P.joint allow D).send j, p <+: piece f b e) → False

/-- During coverage, a short-overrun stop is chosen only if the next
episode has a deep sender. Soundness does not need this restriction. -/
def canPlan (f : ℤ → α) (s : ℤ) (j : Join α M g K r) :=
  (P.run.record f s ≠ none ∨ j.2 ≠ []) → ¬P.CanFinish f s

structure DeepLaw (f : ℤ → α) (e : ℤ) (x : Space M) (promise : ℤ → List α → Prop) : Prop where
  empty : ∀ s, promise s []
  last : ∀ s j y, P.run.Reach f s → s < e → P.ready f e x promise s j →
    piece f s e ∈ D.last j y → y = P.run.state f e x e
  step : ∀ s j b k, P.run.Reach f s → s < b → b < e → P.ready f e x promise s j →
    piece f s b ∈ D.step j k → (∃ p ∈ (P.joint allow D).send k, p <+: piece f b e) →
    P.run.Reach f b ∧ P.ready f e x promise b k
  cover : ∀ s j, P.run.Reach f s → s < e → P.ready f e x promise s j → ¬P.useEarly f s j → P.canPlan f s j →
    piece f s e ∈ D.last j (P.run.state f e x e) ∨
    ∃ t k, s < t ∧ t < e ∧ piece f s t ∈ D.step j k ∧
      P.run.Reach f t ∧ P.ready f e x promise t k ∧ P.canPlan f t k

variable {f : ℤ → α} {e s b : ℤ} {x y : Space M}
  {promise : ℤ → List α → Prop} {j j' : Join α M g K r}

theorem split_physical {X Y Z : Language α} (hs : s ≤ b) (h : piece f s b ∈ X * Y * Z) :
    ∃ k l, s ≤ k ∧ k ≤ l ∧ l ≤ b ∧ piece f s k ∈ X ∧ piece f k l ∈ Y ∧ piece f l b ∈ Z := by
  obtain ⟨_,⟨u,hu,v,hv,rfl⟩,w,hw,he⟩ := h
  obtain ⟨hlen,h₁,h₂⟩ := Run.divide f b hs he.symm
  rw [List.length_append,Nat.cast_add,←add_assoc] at hlen h₁ h₂
  obtain ⟨_,h₃,h₄⟩ := Run.divide f _ (by omega) h₁
  exact ⟨_,_,by omega,by omega,by omega,h₃.symm ▸ hu,h₄.symm ▸ hv,h₂.symm ▸ hw⟩

theorem joint_last (H : P.EarlyLaw allow) (B : P.RegularRun f e)
    (C : P.Separation allow D f e) (G : P.DeepLaw allow D f e x promise)
    (hs : P.run.Reach f s) (hse : s < e) (hj : P.ready f e x promise s j)
    (h : piece f s e ∈ (P.joint allow D).last j y) : y = P.run.state f e x e := by
  obtain ⟨k,l,hsk,hkl,hle,hp,hpad,hq⟩ := split_physical hse.le h
  change piece f k l ∈ D.padding∗ at hpad
  rcases (Language.mem_add ..).mp hp with hp|hp <;>
    rcases (Language.mem_add ..).mp hq with hq|hq
  · obtain ⟨hpl,hpre⟩ := hp
    rw [hj.1] at hpre
    have hsmall := C.small _ _ _ _ _ _ hs hsk hkl hle le_rfl hpre hpad hq
    exact (P.early_sound allow H B hs hj.2.2.1 (hj.2.1.symm.trans hpl.1)
      hsk hle le_rfl hpre hsmall hq).2.2.2.symm
  · exact (C.to_deep _ _ _ _ _ hs hsk hkl hle le_rfl hp.2 hpad (.inl ⟨rfl,y,hq⟩)).elim
  · exact (C.from_deep _ _ _ _ _ _ hs hsk hkl hle le_rfl hp hpad hq).elim
  · apply G.last _ _ _ hs hse hj
    rw [piece_append f hsk (hkl.trans hle),piece_append f hkl hle,←List.append_assoc]
    exact Language.append_mem_mul (Language.append_mem_mul hp hpad) hq

theorem joint_step (H : P.EarlyLaw allow) (B : P.RegularRun f e)
    (C : P.Separation allow D f e) (G : P.DeepLaw allow D f e x promise)
    (hs : P.run.Reach f s) (hsb : s < b) (hbe : b < e) (hj : P.ready f e x promise s j)
    (h : piece f s b ∈ (P.joint allow D).step j j')
    (hnext : ∃ p ∈ (P.joint allow D).send j', p <+: piece f b e) :
    P.run.Reach f b ∧ P.ready f e x promise b j' := by
  obtain ⟨k,l,hsk,hkl,hlb,hp,hpad,hq⟩ := split_physical hsb.le h
  change piece f k l ∈ D.padding∗ at hpad
  rcases (Language.mem_add ..).mp hp with hp|hp <;>
    rcases (Language.mem_add ..).mp hq with hq|hq
  · obtain ⟨hpl,hpre⟩ := hp
    obtain ⟨hpl',hsuf⟩ := hq
    rw [hj.1] at hpre
    have hsmall := C.small _ _ _ _ _ _ hs hsk hkl hlb hbe.le hpre hpad hsuf
    obtain ⟨hb,hc,hr,hy⟩ := P.early_sound allow H B hs hj.2.2.1 (hj.2.1.symm.trans hpl.1)
      hsk hlb hbe.le hpre hsmall hsuf
    exact ⟨hb,hy.symm,hpl'.1.trans hr.symm,hc,hpl'.2.symm ▸ G.empty b⟩
  · exact (C.to_deep _ _ _ _ _ hs hsk hkl hlb hbe.le hp.2 hpad (.inr ⟨j',hq,hnext⟩)).elim
  · exact (C.from_deep _ _ _ _ _ _ hs hsk hkl hlb hbe.le hp hpad hq.2).elim
  · refine G.step _ _ _ _ hs hsb hbe hj ?_ hnext
    rw [piece_append f hsk (hkl.trans hlb),piece_append f hkl hlb,←List.append_assoc]
    exact Language.append_mem_mul (Language.append_mem_mul hp hpad) hq

omit [Monoid M] [Fintype M] in
private theorem send_padded {L R : Language α} {u v : List α}
    (h : u ∈ L) (h' : v ∈ R) : u ++ v ∈ L * D.padding∗ * R := by
  have hnil : [] ∈ D.padding∗ := Language.mem_kstar.mpr ⟨[],rfl,by simp⟩
  simpa only [List.append_nil] using
    Language.append_mem_mul (Language.append_mem_mul h hnil) h'

theorem deep_last_sub (j : Join α M g K r) (y : Space M) :
    D.last j y ≤ (P.joint allow D).last j y := by
  rintro _ ⟨_,⟨u,hu,v,hv,rfl⟩,w,hw,rfl⟩
  exact Language.append_mem_mul
    (Language.append_mem_mul ((Language.mem_add ..).mpr (.inr hu)) hv)
    ((Language.mem_add ..).mpr (.inr hw))

theorem deep_step_sub (j k : Join α M g K r) :
    D.step j k ≤ (P.joint allow D).step j k := by
  rintro _ ⟨_,⟨u,hu,v,hv,rfl⟩,w,hw,rfl⟩
  exact Language.append_mem_mul
    (Language.append_mem_mul ((Language.mem_add ..).mpr (.inr hu)) hv)
    ((Language.mem_add ..).mpr (.inr hw))

theorem joint_cover (H : P.EarlyLaw allow) (B : P.RegularRun f e)
    (G : P.DeepLaw allow D f e x promise)
    (hs : P.run.Reach f s) (hse : s < e) (hj : P.ready f e x promise s j) (hc₀ : P.canPlan f s j) :
    piece f s e ∈ (P.joint allow D).last j (P.run.state f e x e) ∨
    ∃ t k, s < t ∧ t < e ∧ piece f s t ∈ (P.joint allow D).step j k ∧
      P.run.Reach f t ∧ P.ready f e x promise t k ∧ P.canPlan f t k := by
  by_cases he : P.useEarly f s j
  · obtain ⟨hb,hle,hc,hr,k,hsk,hkb,hp,hq⟩ := P.early_available allow H B hs hse hj.2.2.1
      (hj.2.1.symm.trans he.1.1) he.2 x
    have hpre : piece f s k ∈ (P.joint allow D).send j :=
      (Language.mem_add ..).mpr (.inl ⟨he.1,by rwa [hj.1]⟩)
    rcases hle.eq_or_lt with hfin|hlt
    · left
      rw [hfin] at hkb hq
      rw [piece_append f hsk hkb]
      exact send_padded D hpre ((Language.mem_add ..).mpr (.inl hq))
    · refine .inr ⟨_,single (P.run.state f e x (P.run.next f s)),P.run.positive f s,hlt,?_,
        hb,⟨rfl,hr.symm,hc,G.empty _⟩,by simp [canPlan,hr,single]⟩
      rw [piece_append f hsk hkb]
      exact send_padded D hpre ((Language.mem_add ..).mpr (.inl ⟨⟨rfl,rfl⟩,hq⟩))
  rcases G.cover s j hs hse hj he hc₀ with h|⟨t,k,hst,hte,hstep,hb,hready⟩
  · exact .inl (P.deep_last_sub allow D _ _ h)
  · exact .inr ⟨t,k,hst,hte,P.deep_step_sub allow D _ _ hstep,hb,hready⟩

theorem joint_reads (H : P.EarlyLaw allow) (B : P.RegularRun f e)
    (C : P.Separation allow D f e) (G : P.DeepLaw allow D f e x promise) :
    P.run.Reads (P.joint allow D) f e x (P.ready f e x promise) (P.canPlan f) where
  start := ⟨(P.run.state_start f e x).symm,(P.run.record_start f).symm,
    Delayed.start _ _ _,G.empty 0⟩
  can_start := by simp [canPlan,joint,single,run]
  last _ _ _ := P.joint_last allow D H B C G
  step _ _ _ _ := P.joint_step allow D H B C G
  cover _ _ := P.joint_cover allow D H B G

end Program
end StarHeight.EarlyPlan
