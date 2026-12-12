module

public import StarHeight.Program
public import StarHeight.EpisodeOuterWord

/-! Interface between physical transmissions and the shared normal form. -/

@[expose] public section
namespace StarHeight
open OAI.GeneralizedStarHeight RightRegular EpisodeAlgebra
open EpisodeOuter EarlyState
open scoped Computability

variable {α W M J : Type*} [Monoid M] [Fintype M] [AddCommGroup W]

theorem HasSplittings.empty [IsEmpty α] : HasSplittings α := by
  intro M _ _ T
  have nil (w : List α) : w = [] := by
    cases w with
    | nil => rfl
    | cons a _ => exact isEmptyElim a
  have fin (L : Language α) : FinLang L :=
    (Set.finite_singleton ([] : List α)).subset fun w _ => nil w
  refine ⟨0,⟨{ code := ⟨by simp, by simp⟩
               finite := fin _
               D := 0
               sub := le_rfl
               shift := fun _ => 0
               P := fun _ => 0
               Q := fun _ => 0
               finP := fun _ => fin _
               finQ := fun _ => fin _
               sound := by simp [SplitSound]
               available := by simp [SplitAvailable]
               F := 0
               finF := fin _
               inner := ?_ }⟩,fin _⟩
  exact { embed := fun x => (x,1)
          injective := fun _ _ h => congrArg Prod.fst h
          step := fun _ x => x
          zero := fun _ _ => rfl
          lift := by simp
          shift := fun _ => 0
          P := fun _ => 0
          Q := fun _ => 0
          finP := fun _ => fin _
          finQ := fun _ => fin _
          positivePair := by simp
          correct := fun es _ hn => (hn (nil es.flatten)).elim }

namespace EarlyPlan.Program

variable [Nonempty α] [Finite α] {g K r d N l B : ℕ} [NeZero l]
  (P : Program α W M g K r d N)
  {A : Plan α M l B} {C : ClockTests (Tag M l B) W}
  {β : (Fin l → Entry M) → V M} (R : WordReads A P.T P.E C β)

omit [Finite α] in
theorem parses (hcov : P.E.Covariant) : P.run.Parses R.skipped :=
  fun _ hw _ _ hf => R.skipped_parses hcov hw hf

/-- Once the interior tests are verified on physical subwords, the entire
prefix code and both stars can be used without any further language hypotheses. -/
theorem split (L : Transmission α (Space M) J)
    (hcov : P.E.Covariant) (restart : List α → V M) (he : P.shift = R.shift restart)
    (read : ∀ f e x, 0 < e → P.run.Reach f e → P.run.Pieces f e R.skipped →
      ∃ ready plan, P.run.Reads L f e x ready plan) :
    Nonempty (Splitting P.T R.code.episodes) ∧ FinLang (remainder R.code.episodes) := by
  refine ⟨⟨R.toSplitting restart _ L.finite_factors ?_⟩,R.code.remainder_finite⟩
  apply P.run.inner L (P.parses R hcov) (fun x => (x,1)) (fun _ _ h => congrArg Prod.fst h) _ read
  intro w _ x
  change OAI.GeneralizedStarHeight.Homogenization.lift
    (action M (P.T (FreeMonoid.ofList w))) (P.shift w) (x,1) = _
  rw [he,OAI.GeneralizedStarHeight.Homogenization.lift_apply_one]
  rfl

end EarlyPlan.Program
end StarHeight
