module

public import StarHeight.ParamsArrival
public import StarHeight.ParamsCommit
public import StarHeight.DeepDisagreementCover
public import StarHeight.DeepUninterruptedCover
public import StarHeight.DeepPreselection

@[expose] public section

namespace StarHeight.Params.EarlyScales.Concrete.Valid

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers RightRegular
open EarlyPlan EarlyState EpisodeTerminal EpisodeTerminal.Parameters
open DeepHead DeepStop DeepTracking DeepLanguage
open scoped Classical Computability

variable {α M : Type*} [Fintype α] [Nonempty α] [Monoid M] [Fintype M]
  {g K r : ℕ} [NeZero g]
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j} {T : FreeMonoid α →* M} {E : ℤ}
  {B : Concrete S S.clockCorrection T E} (V : B.Valid)

local notation "P" => V.program
local notation "X" => V.tests
local notation "J" => EarlyPlan.Join α M g K r

omit [Fintype α] [Nonempty α] [NeZero g] in
private noncomputable def initial_index (S : EarlyScales C g (Fintype.card M) j) :
    Fin S.messageCount := by
  let z : Fin (2^r) := ⟨0,by positivity⟩
  let row : Program.AdvancedRow r := ⟨false,false,false,false,false,false,false,false,fun _ _ => z⟩
  let head : Program.AdvancedHead S.messageRadius r := ⟨false,z,fun _ => row⟩
  let m : S.Address := ⟨.plain,false,⟨0,by omega⟩,z,z,false,false,head,0,1,none⟩
  let _ : Nonempty (S.Address × Fin copiesPerMessage) :=
    ⟨(m,⟨0,by unfold copiesPerMessage; omega⟩)⟩
  exact ⟨0,Fintype.card_pos⟩

set_option maxHeartbeats 1400000 in
private theorem following_send {f : ℤ → α} {t e : ℤ}
    (he : (P).run.Reach f e) (ht : (P).run.Reach f t) (hte : t < e)
    (hNot : ¬ ShortAbsorb (P).E f t) (state : Space M × Memory M g K r) :
    ∃ w, w ∈ (X).send (state,[]) ∧ w <+: piece f t e ∧ (X).promiseMin ≤ w.length := by
  have hSkip := Boundaries.next_skipped (P).geometry.bounds (P).long he ht hte
  have hRe : ((P).E.evaluate f t).regular = false := hSkip.resolve_right (fun h => hNot (.inl h))
  have hHead : ¬(P).E.headFault f t := fun h => hNot (.inr ⟨hRe,h⟩)
  obtain ⟨v,m,hm,hSend,_⟩ := B.preselect_deep V.index V.β' V.F V.σ V.β V.hE
    state (initial_index S) he ht hte (.restart hRe hHead)
  exact V.candidate_send_prefix v m hm V.physical_covariant ht he hte hSend

set_option maxHeartbeats 1800000 in
/-- Every stage that needs a deep factor has a compatible physical cut and
either ends the word or starts another admissible stage. -/
theorem cover {f : ℤ → α} {e : ℤ} (x : Space M) (hRun : (P).RegularRun f e) :
    ∀ (s : ℤ) (left : J), (P).run.Reach f s → s < e → (P).ready f e x (Program.promised X f e) s left →
      ¬ (P).useEarly f s left → (P).canPlan f s left →
      (∃ right : J, right.2 = [] ∧ Nonempty (Program.DeepCover X f s e left right true)) ∨
      ∃ (b : ℤ) (right : J), b < e ∧ b+(right.2.length:ℤ) ≤ e ∧ Program.promised X f e b right.2 ∧
        (P).canPlan f b right ∧ Nonempty (Program.DeepCover X f s b left right false) := by
  intro s left hs hse hReady hn hCan
  have hSkip := Boundaries.next_skipped (P).geometry.bounds (P).long hRun.parsed hs hse
  have hNeed := (P).needsDeep_on_cover hSkip hReady hn hCan
  obtain ⟨v,m,hm,hSend,hCuts,hCases⟩ := B.preselect_deep V.index V.β' V.F V.σ V.β V.hE
    left.1 (initial_index S) hRun.parsed hs hse hNeed
  have hLeft : Program.promised X f e s left.2 := hReady.2.2.2
  cases hMismatch : mismatch f v.val ((P).E.center s) e with
  | none =>
    exact .inl (V.uninterrupted_cover v m hm hs hRun.parsed hse
      (DeepCross.first_mismatch_before hMismatch) hLeft hSend)
  | some q =>
    obtain ⟨hq,hqEnd⟩ := mismatch_found hMismatch
    obtain ⟨hRoom,hClass⟩ := hCases q hq
    obtain ⟨b,right,kind,_,hb,hSize,hPromise,hEmpty,hNot,hNonempty,hRecord,hCover⟩ :=
      V.disagreement_cover v m hm hs hRun.parsed hse hq hqEnd hLeft hSend hCuts hRoom hClass
        (fun t ht _ hn htReach state => V.following_send hRun.parsed htReach (ht.trans_lt hqEnd) hn state)
    rcases hb.eq_or_lt with rfl|hlt
    · exact .inl ⟨right,hEmpty rfl,by simpa using hCover⟩
    · have hDec : decide (b=e) = false := decide_eq_false hlt.ne
      rw [hDec] at hCover
      obtain ⟨Q⟩ := hCover
      have hVer := V.factorResult Q.toDeepFactor hRun hs hReady hSize V.physical_local (by simp)
      have hPlan : (P).canPlan f b right := by
        apply (P).canPlan_of_cover_stop (kind := kind)
        · intro hKind
          exact ⟨Boundaries.next_skipped (P).geometry.bounds (P).long hRun.parsed hVer.boundary hlt,hNot hKind⟩
        · intro hKind
          exact ⟨(hVer.record rfl).symm.trans (hRecord hKind),not_not.mp (mt hNonempty.mp hKind)⟩
      exact .inr ⟨b,right,hlt,hSize,hPromise,hPlan,⟨Q⟩⟩

end StarHeight.Params.EarlyScales.Concrete.Valid
