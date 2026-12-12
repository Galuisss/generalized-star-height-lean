module

public import StarHeight.ParamsCover
public import StarHeight.ParamsSeparation

/-! The two splittings, the normal form and the universal height bound. -/

@[expose] public section

namespace StarHeight

open scoped Computability Classical

namespace Params.EarlyScales.Concrete.Valid

open EarlyPlan EarlyState

variable {α M : Type*} [Fintype α] [Nonempty α] [Monoid M] [Fintype M]
  {g K r : ℕ} [NeZero g]
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j} {T : FreeMonoid α →* M} {E : ℤ}
  {B : Concrete S S.clockCorrection T E} (V : B.Valid)

local notation "P" => V.program
local notation "X" => V.tests
local notation "A" => B.earlyAllow B.trackingTolerance

theorem deepLaw {f : ℤ → α} {e : ℤ} (x : Space M) (hRun : (P).RegularRun f e) :
    (P).DeepLaw A (X).transmission f e x (Program.promised X f e) := by
  refine (P).deepLaw_of_factors X A f e x _ V.physical_covariant V.physical_local
    (fun _ => rfl) (fun _ => .inl rfl) ?_ ?_ (V.cover x hRun)
  · intro s b left right final F hs _ hr hsize hend
    exact V.factorResult F hRun hs hr hsize V.physical_local hend
  · intro s b left right final F _ _ _ _ hp hsize
    exact Program.promised_of_prefix X hp hsize

/-- One transmission works for every skipped word and every input vector. -/
theorem readers :
    ∃ L : Transmission α (Space M) (EarlyPlan.Join α M g K r),
      ∀ f e x, 0 < e → (P).run.Reach f e → (P).RegularRun f e →
        ∃ ready plan, (P).run.Reads L f e x ready plan := by
  refine ⟨(P).joint A (X).transmission, ?_⟩
  intro f e x _ he hRun
  have hSep := B.separation V.index V.β' V.F V.σ V.β V.hE
    V.physical_covariant V.physical_local he
  exact ⟨_, _, (P).joint_reads A (X).transmission V.earlyLaw hRun hSep (V.deepLaw x hRun)⟩

end Params.EarlyScales.Concrete.Valid

/-- Both finite splittings exist for every homomorphism into a finite monoid. -/
theorem hasSplittings (α : Type*) [Finite α] : HasSplittings α := by
  cases isEmpty_or_nonempty α with
  | inl h => exact HasSplittings.empty
  | inr h =>
    let _ := Fintype.ofFinite α
    intro M _ _ T
    apply Params.EarlyScales.Concrete.exists_splitting_of_readers T
    intro g K r _ C j S δ B V
    exact V.readers

variable {α : Type*} [Finite α]

/-- The normal form with a common prefix code and a common inner base
throughout each finite union. -/
theorem sharedForm (L : Language α) (hL : L.IsRegular) : SharedForm L :=
  (hasSplittings α).form L hL

/-- Theorem 1.2. Each star generator uses at most three sandwich tests per term. -/
theorem normalForm (L : Language α) (hL : L.IsRegular) : NormalForm L :=
  (hasSplittings α).normal L hL

/-- Theorem 1.1. The expression uses the original alphabet. -/
theorem height_two (L : Language α) (hL : L.IsRegular) : AtMost 2 L :=
  (hasSplittings α).height_two L hL

/-- Corollary 12.1, separately on each finite alphabet. -/
theorem height_one_iff (α : Type*) [Finite α] : HeightOne α ↔ HeightOneTests α :=
  (hasSplittings α).height_one_iff

universe u

theorem universal_height_one_iff :
    (∀ (α : Type u) [Finite α], HeightOne α) ↔
      (∀ (α : Type u) [Finite α], HeightOneTests α) :=
  ⟨fun h α _ => (height_one_iff α).mp (h α), fun h α _ => (height_one_iff α).mpr (h α)⟩

end StarHeight
