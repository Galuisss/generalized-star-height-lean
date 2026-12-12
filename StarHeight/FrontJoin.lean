module

public import StarHeight.FrontExclusion
public import StarHeight.DeepLanguagePieces

/-! Exclusion of cross-pairings for an early sender in the joint language. -/

@[expose] public section

namespace StarHeight.EarlyPlan
open OAI.GeneralizedStarHeight WordIntervals EarlyState DeepFilter
open scoped Computability Classical

abbrev DeepTests (α W ι M : Type*) [AddCommGroup W] (g K r : ℕ) :=
  DeepLanguage.Tests α W ι (Space M × Memory M g K r) (Space M)

namespace Program
variable {α W M ι : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N : ℕ}
  {P : Program α W M g K r d N} {allow} {G D n : ℤ}
  {T : DeepTests α W ι M g K r}
  (H : P.FrontLaw T.legal allow G D n)
  {f : ℤ → α} {s k l b e : ℤ}

open DeepLanguage.Tests

structure FrontSetup (H : P.FrontLaw T.legal allow G D n) : Prop where
  terminal : T.terminal = P.E
  length : T.padLength = N
  scales : T.scales = ⟨P.E.scale.restartLength,P.E.scale.stride,G,D,P.E.lag⟩
  positions : T.early = P.S.positions
  extra : T.adjustmentBounds = H.extra
  covariant : T.Covariant
  locality : T.Local

theorem joint_prefix {j : Join α M g K r} {p : List α}
    (hp : p ∈ (P.joint allow T.transmission).send j) : j.2 <+: p := by
  rcases (Language.mem_add ..).mp hp with hp|hp
  · rw [hp.1.2]
    exact List.nil_prefix
  exact hp.1

namespace FrontSetup

variable (U : FrontSetup H)

include U

theorem small (hword : P.run.Reach f e) (hs : P.run.Reach f s)
    (hsk : s ≤ k) (hkl : k ≤ l) (hlb : l ≤ b) (hbe : b ≤ e)
    {x y : Space M} (hp : piece f s k ∈ P.send x)
    (hpad : piece f k l ∈ T.transmission.padding∗)
    (hq : piece f l b ∈ P.receive allow y) : P.SmallChain f s k l := by
  obtain ⟨a,ha,_⟩ := P.sender_at hsk hp
  have he := (P.receiver_at allow hlb hq).1
  change piece f k l ∈ (DeepPads.padding T.terminal.searches.d T.padLength T.legal)∗ at hpad
  rw [U.terminal,U.length] at hpad
  have h₀ := H.early_only_small (l := l) (b := b) hword hs ha.choose
  rw [add_sub_cancel] at h₀
  exact h₀ hkl (hlb.trans hbe) hpad he

theorem against_read (hword : P.run.Reach f e) (hs : P.run.Reach f s)
    (hsk : s ≤ k) (hkl : k ≤ l) {x : Space M} (hp : piece f s k ∈ P.send x)
    (hpad : piece f k l ∈ T.transmission.padding∗)
    {v : ℤ → α} {m : ℤ} {mode : Bool} {j : Join α M g K r} {i : ι} {kind : DeepStop.Kind}
    (he : m ≤ e) (hmode : mode = true → m = e)
    (h : T.ReceiveAt f v l b m mode j.2 j.1 i kind) : False := by
  obtain ⟨a,ha,_⟩ := P.sender_at hsk hp
  change piece f k l ∈ (DeepPads.padding T.terminal.searches.d T.padLength T.legal)∗ at hpad
  rw [U.terminal,U.length] at hpad
  have hr := h.1
  rw [U.terminal,U.scales,U.positions] at hr
  exact H.blocks_exclude_deep hword hs ha.choose (by rwa [add_sub_cancel])
    (by rwa [add_sub_cancel]) U.extra he hmode hr

theorem to_deep (hword : P.run.Reach f e) (hs : P.run.Reach f s)
    (hsk : s ≤ k) (hkl : k ≤ l) (hlb : l ≤ b) (hbe : b ≤ e)
    {x : Space M} (hp : piece f s k ∈ P.send x)
    (hpad : piece f k l ∈ T.transmission.padding∗)
    (hq : (b = e ∧ ∃ y, piece f l b ∈ T.transmission.finish y) ∨
      ∃ j, piece f l b ∈ T.transmission.receive j ∧
        ∃ p ∈ (P.joint allow T.transmission).send j, p <+: piece f b e) : False := by
  have hw : Realizes (piece f l b) l f := realizes_segment _ _ _
  have hend : l+(piece f l b).length = b := by rw [length_piece hlb,add_sub_cancel]
  rcases hq with ⟨rfl,y,hq⟩|⟨j,hq,p,hp',hle⟩
  · obtain ⟨v,i,kind,r,_,hr⟩ := finish_at_of_mem U.covariant U.locality hq hw
    rw [hend] at hr
    exact against_read H U (j := (r,[])) hword hs hsk hkl hp hpad le_rfl (fun _ => rfl) hr
  · have hpr := (joint_prefix hp').trans hle
    have hm : b+j.2.length ≤ e := by
      have h₀ := hpr.length_le
      have := length_piece (f := f) hbe
      omega
    have hf : Realizes (piece f b e) b f := realizes_segment _ _ _
    have hj : Realizes j.2 (l+(piece f l b).length) f := by rw [hend];exact hf.prefix hpr
    obtain ⟨v,i,kind,hr⟩ := receive_at_of_mem U.covariant U.locality hq (hw.append hj)
    rw [List.length_append,Nat.cast_add,←add_assoc,hend] at hr
    exact against_read H U (j := j) hword hs hsk hkl hp hpad hm (by simp) hr

theorem separated (hword : P.run.Reach f e)
    (from_deep : ∀ s k l b j y, P.run.Reach f s → s ≤ k → k ≤ l → l ≤ b → b ≤ e →
      piece f s k ∈ T.transmission.send j → piece f k l ∈ T.transmission.padding∗ →
      piece f l b ∈ P.receive allow y → False) :
    P.Separation allow T.transmission f e :=
  ⟨fun _ _ _ _ _ _ hs h₁ h₂ h₃ h₄ hp => small H U hword hs h₁ h₂ h₃ h₄ hp,from_deep,
   fun _ _ _ _ _ hs h₁ h₂ h₃ h₄ hp => to_deep H U hword hs h₁ h₂ h₃ h₄ hp⟩

end FrontSetup
end Program
end StarHeight.EarlyPlan
