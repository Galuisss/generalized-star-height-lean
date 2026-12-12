module

public import StarHeight.ParamsEarlyCoverage
public import StarHeight.ParamsMiddleCorrection
public import StarHeight.ParamsDeepLocal
public import StarHeight.ProgramSplit

@[expose] public section

namespace StarHeight.Params.EarlyScales.Concrete

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers RightRegular EpisodeAlgebra
open EpisodeOuter EpisodeTerminal EarlyPlan EarlyState
open scoped Classical Computability

variable {α M : Type*} [Fintype α] [Monoid M] [Fintype M]
  {g K r : ℕ} [NeZero g]
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j} {T : FreeMonoid α →* M} {E : ℤ}
  (B : Concrete S S.clockCorrection T E)

def earlyBudget (g : ℕ) : ℕ := localFaultBudget g+8+4*(128*EpisodeClock.netSize)

/-- Common parameters for the two tables and their physical episode layout. -/
structure Valid (B : Concrete S S.clockCorrection T E) where
  index : ∀ a, j a = a.2.1.j
  hE : 0 ≤ E
  budget : earlyBudget g ≤ K
  β : (Fin g → Entry M) → V M
  β' : EarlyState.Shift M (Space M) (ZMod 2) g
  outerLine : ∀ d x, ∃ i : Fin g, ∀ m,
    action M (actualProduct (Function.update d i m)) x + β (Function.update d i m) =
      action M (actualProduct d) x + β d
  β_diag : ∀ d, β (predictedCell d d) = 0
  hTable : ∀ ψ, ShiftTableProperty g (ObservedInner.table ψ) (β' ψ)

namespace Valid

variable {B} (V : B.Valid)

local notation "P₀" => B.clocks.placement
local notation "A" => B.parameters
local notation "C₀" => B.clocks.tests
local notation "π" => ((2:ℤ)^r*B.ell)

noncomputable abbrev F : (ℤ → α) → ℤ → Frame M :=
  frame ((P₀).sources.plan T A) T A C₀ V.β (fun f s => (B.scheme.contact B.terminalBase f s).map Prod.snd)

variable [Nonempty α]

noncomputable def reads : WordReads ((P₀).sources.plan T A) T A C₀ V.β :=
  B.outer.wordReads V.β V.outerLine

noncomputable def restartShift (w : List α) : RightRegular.V M :=
  ((V.F (Parameters.streamOf w) 0).apply 1 (0,1)).1

noncomputable abbrev σ : List α → RightRegular.V M := V.reads.shift V.restartShift

noncomputable abbrev program := B.program V.index V.β' V.F V.σ

noncomputable abbrev tests := B.tests V.index V.β' V.F V.σ V.β

noncomputable abbrev mail := B.mail V.index V.β' V.F V.σ V.β

local notation "P" => V.program

theorem hF : V.F = frame ((P₀).sources.plan T (P).E) T (P).E C₀ V.β (P).contactOrigin := rfl

theorem hσ : (P).shift = V.reads.shift ((P).restartShift (P₀).sources C₀ V.β) := rfl

theorem covariant : (P).E.Covariant := B.programCovariant V.index V.β' V.F V.σ

theorem width_pos : 0 < (P).E.scale.width := (P).geometry.bounds.width_pos

theorem long : 60*(P).E.scale.width ≤ (P).E.scale.restartLength := by
  have hEq : (P).E.scale.width = π := B.width_eq
  rw [hEq]
  change 60*π ≤ B.restart
  have h := B.restart_large
  have hp : 0 < π := by have := B.ell_pos; positivity
  omega

theorem frameWindows : (P).FrameWindows (P₀).sources :=
  B.frameWindows V.index V.β' V.F V.σ (by
    have hW : (P).E.scale.width = π := B.width_eq
    have h := V.long
    rw [hW] at h
    exact h)

theorem offChoice_none {z : B.clocks.Value} (hz : z ∉ (P).E.badClock) :
    (C₀).offChoice z = none := by
  unfold ClockTests.offChoice
  apply dite_eq_right
  rintro ⟨p,hne,hEdge⟩
  obtain ⟨a,b⟩ := p
  obtain ⟨i,hi⟩ := B.clocks.spec.interior z hz a
  have he := hi i (by simpa only [dist_self] using B.clocks.spec.radius_pos)
  have hDiag : (C₀).Edge z a a := ⟨i,he.1,z-i,he.2,by abel⟩
  rcases (C₀).graph z with h | ⟨a',b',h',hab,hUnique⟩
  · exact hne (h _ _ hEdge)
  · obtain ⟨hl,hr⟩ := hUnique _ _ hDiag
    exact h' (hl.symm.trans hr)

set_option maxHeartbeats 1400000 in
theorem regularRun {f : ℤ → α} {e : ℤ} (hReach : (P).run.Reach f e)
    (hPieces : (P).run.Pieces f e V.reads.skipped) : (P).RegularRun f e := by
  have H := V.frameWindows
  have hSlope : 0 ≤ (P₀).sources.references.rightSlope := (P₀).referenceBands.slope_nonneg
  have hOuter : (0:ℤ) < S.outerMod := by exact_mod_cast S.outerMod_pos
  have hWide : ((P).E.searches.B-1)*(P).E.searches.S+(P).S.H ≤ 2*(P).E.searches.d := by
    let D := B.clocks.terminalSizes
    have hh := D.spacing_eq
    have hD : 0 ≤ D.H := D.H_nonneg
    have hW := D.span_nonneg
    have hS := D.slope_pos
    have hMul : 0 ≤ (D.Be:ℤ)*D.slope := by positivity
    change ((D.Be:ℤ)-1)*D.slope+D.H ≤ 2*D.spacing
    rw [sub_mul,one_mul]
    omega
  have hFrame (s : ℤ) (hs : (P).run.Reach f s) (hse : s < e) : (P).FrameLaw f s := by
    have hPiece := hPieces s hs hse
    have hEp : piece f s ((P).run.next f s) ∈ V.reads.code.episodes := V.reads.skipped_sub hPiece
    apply (P).frame_eq_act (P₀).sources C₀ V.β V.reads V.covariant hOuter hSlope V.hF V.hσ
      H.early ⟨S.earlyEnd_nonneg,H.early_le⟩ H.restart hEp
    · intro t hContact hMarked
      exact (P).marked_frame_conditions (P₀).sources C₀ V.β H rfl hWide (fun _ => V.offChoice_none)
        hContact hMarked
    · intro hr f₀ hf₀
      have hf : Realizes (piece f s ((P).run.next f s)) s f := by
        rw [realizes_iff_segment]
        simp [piece,length_segment]
      have hKind := (V.reads.actual_at V.covariant hEp hf).2
      exact (P).restart_word_frame_read (P₀).sources C₀ V.β H
        (by
          obtain ⟨p,hp⟩ := B.positions_nonempty
          exact ⟨p,hp,(S.position_room hp).1.le⟩)
        V.reads ⟨hEp,hKind.symm.trans hr⟩ hf₀
  exact ⟨hReach,fun s hs hse => (P).plainLaw_of_frameLaw (P₀).sources C₀ V.β V.hF (hFrame s hs hse),hFrame⟩

theorem earlyLaw : (P).EarlyLaw (B.earlyAllow B.trackingTolerance) :=
  B.earlyLaw_of_budget V.index V.β' V.F V.σ V.hE V.budget B.trackingTolerance le_rfl
    V.covariant V.β V.hF V.hTable

theorem finish {J : Type*} (T₀ : Transmission α (Space M) J)
    (read : ∀ f e x, 0 < e → (P).run.Reach f e → (P).RegularRun f e →
      ∃ ready plan, (P).run.Reads T₀ f e x ready plan) :
    ∃ X : Language α, Nonempty (Splitting T X) ∧ FinLang (remainder X) := by
  refine ⟨V.reads.code.episodes, (P).split V.reads T₀ V.covariant V.restartShift rfl ?_⟩
  exact fun f e x hpos hReach hPieces => read f e x hpos hReach (V.regularRun hReach hPieces)

end Valid

omit [NeZero g] in
theorem exists_valid (T : FreeMonoid α →* M) :
    ∃ (g' K' r' : ℕ) (hg : 0 < g') (C' : EpisodeCompetition.Compact (EarlyPlan.Label M g' K') K' r')
      (S' : EarlyScales C' g' (Fintype.card M) (fun a => a.2.1.j))
      (B' : Concrete S' S'.clockCorrection T 0),
      let _ : NeZero g' := ⟨hg.ne'⟩
      Nonempty B'.Valid := by
  obtain ⟨n,h₀,hOuter⟩ := exists_shiftTable (Entry M) (V M) (V M)
  obtain ⟨m,_,hInner⟩ := exists_shiftTable M (Space M) (Space M)
  let g' := max n m
  let K' := earlyBudget g'
  have hng : n ≤ g' := le_max_left _ _
  have hmg : m ≤ g' := le_max_right _ _
  have hg : 0 < g' := by omega
  let _ : NeZero g' := ⟨hg.ne'⟩
  obtain ⟨β,hDiag,hLine⟩ := hOuter g' hng (fun d x => action M (actualProduct d) x)
    (Set.range (fun d : Fin g' → M => predictedCell d d)) (fun _ => 0)
    (predicted_cells_pairwise (h₀.trans hng))
  choose β' _ hTable using fun ψ : M → EndMap M => hInner g' hmg
    (fun d x => ObservedInner.table ψ d x) ∅ (fun _ => 0) (by simp)
  obtain ⟨r',⟨C'⟩⟩ := EpisodeCompetition.compact_exists (EarlyPlan.Label M g' K') K'
  obtain ⟨S'⟩ := EarlyScales.exists_scales (C := C') (j := fun a => a.2.1.j) (m := Fintype.card M)
  obtain ⟨B₁⟩ := S'.exists_concrete S'.clockCorrection T 0 le_rfl
  exact ⟨g',K',r',hg,C',S',B₁,⟨⟨fun _ => rfl,le_rfl,le_rfl,β,β',hLine,
    fun d => hDiag ⟨d,rfl⟩,hTable⟩⟩⟩


omit [NeZero g] in
theorem exists_splitting_of_readers [Nonempty α] (T : FreeMonoid α →* M)
    (inner : ∀ {g K r : ℕ} [NeZero g]
      {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
      {j : EarlyPlan.Label M g K → Fin g} {S : EarlyScales C g (Fintype.card M) j}
      {δ : ℤ} (B : Concrete S S.clockCorrection T δ) (V : B.Valid),
      ∃ L : Transmission α (Space M) (EarlyPlan.Join α M g K r),
        ∀ f e x, 0 < e → V.program.run.Reach f e → V.program.RegularRun f e →
          ∃ ready plan, V.program.run.Reads L f e x ready plan) :
    ∃ X : Language α, Nonempty (Splitting T X) ∧ FinLang (remainder X) := by
  obtain ⟨g,K,r,hg,C,S,B,⟨V⟩⟩ := exists_valid T
  let _ : NeZero g := ⟨hg.ne'⟩
  obtain ⟨L,hL⟩ := inner B V
  exact V.finish L hL

end StarHeight.Params.EarlyScales.Concrete
