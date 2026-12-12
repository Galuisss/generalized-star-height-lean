/- Parameter selection and cut verifications adapted from OpenAI's
   OAI.Computability.StarHeight.EpisodeHeight (Apache-2.0).
   Retain the actual cuts and the periodic covers before computing any heights. -/
module

public import StarHeight.Truncation

@[expose] public section
namespace StarHeight

open OAI.GeneralizedStarHeight EpisodeAlgebra WordIntervals LocalMarkers PeriodicTemplates
open SplitMetadata SourceSchedule AffineRecovery
open SourceSchedule.Early

/-- A common period bound for the unbounded middle portions of the episodes and remainders. -/
def PeriodicCover {α : Type*} (d : ℕ) (E : Language α) : Prop :=
  ∃ N tail : ℕ, ∀ w ∈ E, w.length ≤ N + tail ∨ ∃ (f v : ℤ → α) (p : ℕ),
    Realizes w 0 f ∧ N + tail ≤ w.length ∧ 0 < p ∧ p ≤ d ∧
    Function.Periodic v (p : ℤ) ∧ AgreesOn f v N (w.length - tail)

variable {Alphabet M : Type*} [Finite Alphabet] [Nonempty Alphabet] [Monoid M] [Fintype M]

omit [Finite Alphabet] in
open scoped Classical in
private theorem schedule {C : Type*} [Fintype C] {g g' μ B : ℕ}
    {clock : RobustClock.Specification (Tag M (RightRegular.V M) g B)
      (Roster M (RightRegular.V M × ZMod 2) (ZMod 2) g' μ) C}
    {reserved : Roster M (RightRegular.V M × ZMod 2) (ZMod 2) g' μ → ℤ}
    (S : Early (Alphabet := Alphabet) clock B (Fintype.card M) (fun i => i.1.j) reserved)
    (L : Late Alphabet B S.diameter (S.sweepWidth g) (S.envelope g) (S.β (Fin.last g')))
    (hB : 0<B) (T : FreeMonoid Alphabet →* M)
    (β : M → M → (Fin g → M) → (RightRegular.V M))
    (γ : (M → ((RightRegular.V M) × (ZMod 2) →ₗ[(ZMod 2)] (RightRegular.V M) × (ZMod 2))) → (Fin g' → M) → (RightRegular.V M) × (ZMod 2))

    (hmod : ∀ i j i' j', i ≠ j → i' ≠ j' → (i,j) ≠ (i',j') →
      (reserved i-reserved j)%B ≠ (reserved i'-reserved j')%B)
    (hμ : 20*(10000000*Real.log (2*Fintype.card (Tag M (RightRegular.V M) g B))+4*(g+1))+10<μ)
    (hβ : ∀ a c, ShiftTableProperty g (ClockAffine.productTable (RightRegular.action M) a c) (β a c))
    (hγ : ∀ ψ, ShiftTableProperty g' (ObservedInner.table ψ) (γ ψ))
    (innerReference : Roster M ((RightRegular.V M) × (ZMod 2)) (ZMod 2) g' μ) (outerReference : ℤ)
    (hr : outerReference∈(S.cuts g).offsets) :
    Nonempty (DoubleSplit T (L.endRule.complete L.lag)) ∧
    PeriodicCover L.endRule.d (L.endRule.complete L.lag) ∧
    PeriodicCover L.endRule.d (remainder (L.endRule.complete L.lag)) := by
  classical
  let ρ := RightRegular.action M
  let reference := innerReference
  let A := S.parameters g L hB
  have hw₀ : 0≤A.w₀ := Int.natCast_nonneg _
  have hm := L.decoder_margins hB S.diameter_pos.le (S.sweepWidth_pos g).le
  have his : SplitSound (A.failedDomain L.lag) (InnerStream.wordUpdate A clock T ρ β S.β γ L.lag)
      (InnerStream.prefixLanguage T S.β γ S.p)
      (InnerStream.suffixLanguage A clock T ρ β S.β S.p L.lag reference) := by
    apply InnerStream.word_sound A clock T ρ β S.β γ S.p L.lag reference
        S.β_strict S.β_zero S.block hw₀ (fun f b he => S.episode_visible g L hB he)
    · intro f b he a i
      have hh := S.roster_visible L hB (s := 0) (by simpa only [A,parameters,zero_add] using he) a i
      convert hh using 1 <;> simp only [SuffixDecoder.origin,zero_add] <;> congr 1 <;> ring
    · intro a
      have hh := difference_bound S.p a reference
      change |S.p a-S.p reference|≤S.diameter at hh
      change (L.endRule.d:ℤ)^2≤L.endRule.K-_
      omega
    · intro a
      exact (difference_bound S.p a reference).trans_lt hm.2.2
    · exact fun f b he => S.episode_last g L he
  have hia : SplitAvailable (A.failedDomain L.lag) 0 (InnerStream.wordUpdate A clock T ρ β S.β γ L.lag)
      (InnerStream.prefixLanguage T S.β γ S.p)
      (InnerStream.suffixLanguage A clock T ρ β S.β S.p L.lag reference) := by
    apply InnerStream.word_available A clock T ρ β S.β γ S.p L.lag reference
      S.β_strict.monotone S.β_zero S.block hw₀ (fun f b he => S.episode_visible g L hB he) (fun f b he => S.episode_last g L he)
    intro f b he hf x
    simpa only [zero_add] using S.inner_available L hB T ρ β γ hmod hμ hγ reference
      (s := 0) (by simpa only [A,parameters,zero_add] using he) (by simpa only [A,parameters,zero_add] using hf) x
  have hs := OuterStream.word_sound A (S.cuts g) clock T ρ β (S.geometry g L hB)
    L.lag outerReference hw₀ (fun f b he => S.episode_visible g L hB he)
  have ha : SplitAvailable (L.endRule.complete L.lag) (A.failedDomain L.lag)
      (OuterStream.wordUpdate A clock T ρ β L.lag)
      (OuterStream.prefixLanguage A (S.cuts g) clock T ρ β L.lag)
      (OuterStream.suffixLanguage A (S.cuts g) clock T ρ outerReference) := by
    apply OuterStream.word_available A (S.cuts g) clock T ρ β L.lag outerReference hw₀
      (fun f b he => S.episode_visible g L hB he)
    intro f b he hn x
    simpa only [A,parameters,zero_add] using S.outer_available L hB T ρ β hβ hr
      (s := 0) (by simpa only [A,parameters,zero_add] using he) (by simpa only [A,parameters,zero_add] using hn) x
  refine ⟨⟨L.endRule.prefix_code L.lag,A.failedDomain L.lag,A.failedDomain_subset L.lag,
    OuterStream.wordShift A clock T ρ β L.lag,?_,
    fun w => (InnerStream.wordLinear A clock T ρ β S.β L.lag w).toAddMonoidHom,
    InnerStream.wordShift A clock T ρ β S.β γ L.lag,?_,?_⟩,?_,?_⟩
  · rw [OuterStream.wordUpdate_affine A clock T ρ β L.lag] at hs ha
    exact ⟨_,_,hs,ha⟩
  · intro w hw z
    have he := (A.endRule.complete_realizes hw.1 (stream_realizes w)).2
    rw [InnerStream.wordLinear_lift A clock T ρ β S.β S.β_strict.monotone S.β_zero
      (S.episode_last g L he) (S.episode_inner_start g L hB he)]
    exact Homogenization.lift_apply_one _ _ _
  · rw [InnerStream.wordUpdate_affine A clock T ρ β S.β γ L.lag] at his hia
    exact ⟨_,_,his,hia⟩
  · obtain ⟨N,hN⟩ := L.endRule.ending_middle (L.endRule.complete L.lag) L.lag.natAbs
      (fun w hw => by
        obtain ⟨f,hf,_,he⟩ := hw
        exact ⟨f,L.lag,hf,by simp,he⟩)
    exact ⟨N,_,hN⟩
  · obtain ⟨N,hN⟩ := L.endRule.remainder_middle L.lag
      (fun _ _ he => (S.episode_visible g L hB he).base)
    exact ⟨N,_,hN⟩

theorem periodic_schedule (T : FreeMonoid Alphabet →* M) :
    ∃ E : Language Alphabet, Nonempty (DoubleSplit T E) ∧
      ∃ d, PeriodicCover d E ∧ PeriodicCover d (remainder E) := by
  let ρ := RightRegular.action M
  classical
  let : Fintype Alphabet := Fintype.ofFinite Alphabet
  obtain ⟨g,hg,hs₁⟩ := exists_shift_table (A := M) (K := ZMod 2) (S := (RightRegular.V M))
  let β : M → M → (Fin g → M) → (RightRegular.V M) := fun a c => (hs₁ (ClockAffine.productTable ρ a c)).choose
  have hβ : ∀ a c, ShiftTableProperty g (ClockAffine.productTable ρ a c) (β a c) :=
    fun a c => (hs₁ (ClockAffine.productTable ρ a c)).choose_spec
  obtain ⟨g',hg',hs₂⟩ := exists_shift_table (A := M) (K := ZMod 2) (S := (RightRegular.V M) × (ZMod 2))
  let γ : (M → ((RightRegular.V M) × (ZMod 2) →ₗ[(ZMod 2)] (RightRegular.V M) × (ZMod 2))) → (Fin g' → M) → (RightRegular.V M) × (ZMod 2) :=
    fun ψ => (hs₂ (ObservedInner.table ψ)).choose
  have hγ : ∀ ψ, ShiftTableProperty g' (ObservedInner.table ψ) (γ ψ) :=
    fun ψ => (hs₂ (ObservedInner.table ψ)).choose_spec
  let κ := Fintype.card (Kind M ((RightRegular.V M) × (ZMod 2)) (ZMod 2) g')
  obtain ⟨μ,hμpos,hμ⟩ := exists_copies (M := M) (S := (RightRegular.V M)) g κ (by omega)
  let P := Roster M ((RightRegular.V M) × (ZMod 2)) (ZMod 2) g' μ
  let B := SlotResidues.slotModulus P
  have hB : 0<B := SlotResidues.slotModulus_pos P
  have hμ' : 20*(10000000*Real.log (2*Fintype.card (Tag M (RightRegular.V M) g B))+4*(g+1))+10<μ := by
    simpa only [B,SlotResidues.slotModulus,P,Fintype.card_prod,Fintype.card_fin,κ] using hμ
  let : Nonempty (Tag M (RightRegular.V M) g B) := ⟨Sum.inr ⟨0,⟨0,hB⟩,1,0,0⟩⟩
  obtain ⟨clock⟩ := RobustClock.exists_clock (Tag M (RightRegular.V M) g B) P
  have honto : Function.Surjective (fun i : P => i.1.j) := by
    intro j
    exact ⟨(⟨j,0,0,fun _ => 1,fun _ => 0⟩,⟨0,hμpos⟩),rfl⟩
  let reference : P := (⟨⟨0,by omega⟩,0,0,fun _ => 1,fun _ => 0⟩,⟨0,hμpos⟩)
  obtain ⟨S⟩ := exists_early (Alphabet := Alphabet) clock B (Fintype.card M) hB
    (fun i : P => i.1.j) honto (SlotResidues.reserved P)
  obtain ⟨L⟩ := S.exists_full_late hB g
  let j : Fin g := ⟨0,by omega⟩
  have hr : (S.cuts g).main j∈(S.cuts g).offsets := by
    simpa only [OuterStream.Cuts.base,Nat.cast_zero,zero_mul,add_zero] using
      (S.cuts g).offset_mem (.inl j) 0 S.R_pos
  have h := schedule S L hB T β γ
    (SlotResidues.reserved_distinct P) hμ' hβ hγ reference ((S.cuts g).main j) hr
  exact ⟨_,h.1,_,h.2⟩

end StarHeight
