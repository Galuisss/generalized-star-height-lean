module

public import StarHeight.ParamsSchemeGeometry
public import StarHeight.ParamsOuterPeriodic
public import StarHeight.EpisodeOuterAssemble

/-! Install the concrete outer word tests with the early contact rule. -/

@[expose] public section

open OAI.GeneralizedStarHeight LocalMarkers StreamShift
open StarHeight.EpisodeOuter StarHeight.EpisodeTerminal
open scoped Classical

namespace StarHeight.Params

variable {α M V : Type*} [Fintype α] [Nonempty α] [Monoid M] [Fintype M]
  [AddCommGroup V] [MetricSpace V] {g K r : ℕ} [NeZero g]

namespace PlacedOuter

variable (P : PlacedOuter α g)

local notation "C" => P.placement
local notation "Q" => P.placement.scales
local notation "S" => P.sources

omit [Nonempty α] [NeZero g] in
theorem extra_inside (u : Fin (Q).B) :
    (S).references.rightSource.center-(S).references.rightWidth ≤ (S).extra.center+(S).extra.left u.val ∧
      (S).extra.center+(S).extra.right u.val ≤ (S).references.rightSource.center+(S).references.rightWidth := by
  let X := (Q).extra α
  let R := (Q).extraRole α
  let h := X.right R.extension ((Q).B-1 : ℤ)
  have hu : (0 : ℤ) ≤ u.val := by positivity
  have hu' : (u.val : ℤ) < (Q).B := by exact_mod_cast u.isLt
  have hL := X.left_nonneg hu
  have hU := X.right_le_max R.extension hu'
  change X.right R.extension u.val ≤ h at hU
  have hd : (0 : ℤ) ≤ X.spacing := by positivity
  have hD : (2 : ℤ) ∣ h := (dvd_mul_right _ _).trans (X.right_dvd R.extension _)
  obtain ⟨w,hw⟩ := hD
  change (C).extraCenter g+h/2-(X.spacing+h/2) ≤ (C).extraCenter g+X.left u.val ∧
    (C).extraCenter g+X.right R.extension u.val ≤ (C).extraCenter g+h/2+(X.spacing+h/2)
  omega

omit [Nonempty α] [NeZero g] in
theorem offsets_nonempty (role : Role g) (idx : Fin (Q).B) : ((S).offsets role idx).Nonempty := by
  have hm := (Q).main_pos
  have ho := (Q).ordinary_pos
  have hx := (Q).extra_pos
  have hF := Nat.factorial_pos (Q).monoidCard
  have hD := (Q).ordinary.spacing_ge
  have hX := ((Q).extra α).spacing_ge
  have hd₀ : 0 < (Q).ordinary.spacing := by omega
  have hA : 0 < (Q).dA := by unfold OuterScales.dA; positivity
  have he : 0 < ((Q).extra α).spacing := by omega
  cases role with
  | left =>
    refine ⟨_,progressionOffsets_mem.mpr ⟨0,?_ ,rfl⟩⟩
    change 0 < (Q).dA*(Q).monoidCard.factorial*(Q).meshOrdinary
    positivity
  | ordinary j =>
    refine ⟨_,progressionOffsets_mem.mpr ⟨0,?_ ,rfl⟩⟩
    change 0 < (Q).ordinary.spacing*(Q).monoidCard.factorial*(Q).meshOrdinary
    positivity
  | main j => exact ⟨_,progressionOffsets_mem.mpr ⟨0,hm,rfl⟩⟩
  | extra =>
    refine ⟨_,progressionOffsets_mem.mpr ⟨0,?_ ,rfl⟩⟩
    change 0 < ((Q).extra α).spacing*(Q).monoidCard.factorial*(Q).meshExtra
    positivity

omit [Nonempty α] [NeZero g] in
theorem allOffsets_range {a : ℤ} (ha : a ∈ (S).raw.allOffsets (M := Unit)) :
    (C).gap ≤ a ∧ a ≤ P.lastOffset := by
  obtain ⟨⟨role,idx⟩,_,ha'⟩ := Finset.mem_biUnion.mp ha
  exact P.offsets_range ha'

omit [Nonempty α] [MetricSpace V] [NeZero g] in
theorem ordinary_of_not_fault {T : FreeMonoid α →* M} {E : Parameters α V}
    {f : ℤ → α} {s : ℤ} {u : Fin (Q).B}
    (hi : ((S).plan T E).index f s = u.val)
    (hRef : ((S).references.references f).select (Q).B (s+(C).lag) ≠ none)
    (hf : ¬ P.localFault f (s+(C).lag)) (j : Fin (g+1)) :
    ¬ (((S).ordinary j).window f).Fault (s+(C).lag) u.val := by
  cases h : ((S).references.references f).select (Q).B (s+(C).lag) with
  | none => exact (hRef h).elim
  | some m =>
    have he : (m-(s+(C).lag))%(Q).B = u.val := by
      unfold Plan.index at hi
      change (((S).references.references f).select (Q).B (s+(C).lag)).elim 0
        (fun m => (m-(s+(C).lag))%(Q).B) = u.val at hi
      rwa [h] at hi
    intro hn
    exact hf (.inr ⟨m,h,.inl ⟨j,he.symm ▸ hn⟩⟩)

omit [Nonempty α] [MetricSpace V] [NeZero g] in
theorem extra_of_not_fault {T : FreeMonoid α →* M} {E : Parameters α V}
    {f : ℤ → α} {s : ℤ} {u : Fin (Q).B}
    (hi : ((S).plan T E).index f s = u.val)
    (hRef : ((S).references.references f).left (s+(C).lag) ≠ none)
    (hf : ¬ P.localFault f (s+(C).lag)) :
    ¬ ((S).extra.window f).Fault (s+(C).lag) u.val := by
  cases h : ((S).references.references f).left (s+(C).lag) with
  | none => exact (hRef h).elim
  | some m =>
    have hSel : ((S).references.references f).select (Q).B (s+(C).lag) = some m := by
      unfold EpisodeLocal.References.select
      rw [h]
    have he : (m-(s+(C).lag))%(Q).B = u.val := by
      unfold Plan.index at hi
      change (((S).references.references f).select (Q).B (s+(C).lag)).elim 0
        (fun m => (m-(s+(C).lag))%(Q).B) = u.val at hi
      rwa [hSel] at hi
    intro hn
    exact hf (.inr ⟨m,hSel,.inr ⟨hRef,he.symm ▸ hn⟩⟩)

end PlacedOuter

namespace EarlyScales

variable {C₀ : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  (S : EarlyScales C₀ g (Fintype.card M) j) (P : PlacedOuter α g)
  (hB : 0 < (2:ℕ)^r)
  (Norm : Normalization α (P.terminalSizes (2^r) hB).spacing)
  (hmod : Norm.endpointMod = 2^r)
  (ell N : ℤ) (clock : ℤ →+ V) (W : Set V)
  (δ : Template α (P.terminalSizes (2^r) hB).spacing → Template α (P.terminalSizes (2^r) hB).spacing → ℤ)

local notation "C" => P.placement
local notation "Q" => P.placement.scales
local notation "D" => P.terminalSizes (2^r) hB
local notation "A" => TerminalSizes.withoutContacts (P.terminalSizes (2^r) hB) α Norm hmod P.placement.lag ell N clock W P.localFault (TemplatePhases.adjustmentFn δ)
local notation "π" => ((2:ℤ)^r*ell)

set_option maxHeartbeats 1800000 in
noncomputable def wordSetup (T : FreeMonoid α →* M) (F : ClockTests (Tag M g (Q).B) V) (ρ : ℝ)
    (hH : S.margin = (Q).H) (hCard : (Q).monoidCard = Fintype.card M)
    (hBe : (2:ℕ)^r ∣ (Q).B) (hell : 0 < ell)
    (hNorm : Norm.bound ≤ π) (hHπ : (Q).H ≤ π)
    (hLag₀ : (C).earlyEnd+(D).adjustLength ≤ (C).lag)
    (hLag₁ : 6*(Q).H+1 ≤ (C).lag)
    (hHead : (C).lag+(D).head α ≤ N-30*π)
    (hA : (D).adjustLength ≤ π)
    (hCut : (C).lag+P.lastOffset ≤ 19*π)
    (hBall : ∀ z ∉ W, ∀ tag, ∃ c, ∀ x, dist x c < ρ → x ∈ F.send tag ∧ z-x ∈ F.receive tag)
    (hMain : ∀ j idx z, ∃ a ∈ P.sources.offsets (.main j) idx, dist (clock a) z < ρ)
    (hLeft : ∀ p : ℕ, 0 < p → p < (Q).dA →
      ∀ z, ∃ a ∈ (Q).leftRole.periodOffsets (C).leftCenter p, dist (clock a) z < ρ)
    (hOrd : ∀ (j : Fin (g+1)) (u : Fin (Q).B) p, 0 < p → p < (Q).ordinary.spacing →
      ∀ z, ∃ a ∈ ((Q).ordinaryRole α).periodOffsets
        ((C).ordinaryCenter j+(Q).ordinary.right ((Q).ordinaryRole α).extension u.val) p,
        dist (clock a) z < ρ)
    (hExtra : ∀ (u : Fin (Q).B) p, 0 < p → p < ((Q).extra α).spacing →
      ∀ z, ∃ a ∈ ((Q).extraRole α).periodOffsets
        ((C).extraCenter g+((Q).extra α).right ((Q).extraRole α).extension u.val) p,
        dist (clock a) z < ρ) :
    P.sources.WordSetup T ((S.scheme P (A)).terminal (A)) F ρ := by
  let E := (S.scheme P (A)).terminal (A)
  let h := (N-11*π).toNat
  have hp : 0 < π := by positivity
  have hH₀ := (Q).H_nonneg
  have hLagSrc : P.sources.lag = (C).lag := rfl
  have hLag : 0 ≤ (C).lag := by have := P.early_nonneg; have := P.lag_large; omega
  have hHead₀ : 0 < (D).head α := by
    unfold TerminalSizes.head TerminalSizes.offset
    have := (D).outerHead_nonneg
    have := (D).span_nonneg
    have := (D).H_nonneg
    have := (D).width_nonneg
    have := (Int.natCast_nonneg _).trans ((D).rule α).radius_ge
    have hAux : 0 ≤ (D).auxiliary := by
      unfold TerminalSizes.auxiliary
      have := (D).width_nonneg
      have := (D).span_nonneg
      positivity
    positivity
  have hHeadGeom : P.lastOffset ≤ (D).head α := (D).outerHead_le_head (α := α)
  have hB₀ : 0 ≤ N-30*π := by omega
  have hCast : (h : ℤ) = N-11*π := by dsimp [h]; exact Int.toNat_of_nonneg (by omega)
  have hHead' : (C).lag+(D).head α ≤ (h : ℤ) := by omega
  have hLoc : ∀ {t : ℤ} {f f' : ℤ → α}, |t| ≤ 2*(Q).H → AgreesOn f f' 0 h →
      (P.localFault f (t+(C).lag) ↔ P.localFault f' (t+(C).lag)) := by
    intro t f f' ht he
    have htb := abs_le.mp ht
    have hS := P.lastOffset_nonneg
    exact P.localFault_congr (by omega) (by omega) he
  have hVisible := S.scheme_visible P hB Norm hmod ell N clock W (TemplatePhases.adjustmentFn δ)
    (s := 0) (l := 0) (b := h) hH (by omega) (by omega)
  have hπcast : ((D).Be : ℤ)*ell = π := by
    change ((2^r : ℕ) : ℤ)*ell = _
    push_cast
    rfl
  have hBounds : (A).Bounds :=
    (D).withoutContacts_bounds α Norm hmod (C).lag ell N clock W P.localFault _ hell (by rwa [hπcast])
  have hBounds' : E.Bounds := (S.scheme P (A)).terminal_bounds (A) hBounds
    (by change S.margin ≤ ((D).Be : ℤ)*ell; rwa [hH,hπcast])
  have hBase : (2:ℤ)^r ∣ ((Q).B : ℤ) := by exact_mod_cast hBe
  have hHeadTerm₀ : (A).Visible 0 0 h :=
    (D).terminal_visible Norm hmod (C).lag ell N clock W P.localFault (TemplatePhases.adjustmentFn δ)
      (s := 0) (l := 0) (b := h) (by
        have := P.lastOffset_nonneg
        change 0 ≤ 0+(C).lag+P.lastOffset+P.lastOffset
        omega) (by omega) (by rw [hπcast]; omega)
  have hHeadTerm : E.Visible 0 0 h := ⟨hHeadTerm₀.search,hHeadTerm₀.aux_left,hHeadTerm₀.aux_right,hHeadTerm₀.end_right⟩
  refine {
    bounds := hBounds'
    modulus_pos := (Q).B_pos
    width_div_modulus := hBase
    same_lag := rfl
    restart_large := by change 30*π ≤ N; omega
    head := h
    head_pos := by omega
    head_bound := by change (h : ℤ) ≤ N-11*π; omega
    terminal_window := hHeadTerm
    terminal_stop := by change π+(N-12*π) ≤ (h : ℤ); omega
    head_local := ?_
    contact_local := ?_
    normalization_mod := ?_
    normalization_translate := ?_
    adjustment_translate := ?_
    early_nonneg := P.early_nonneg
    patch_min := ?_
    patch_end := ?_
    all_windows := ?_
    order := P.anchorOrder (s := 0) (by change 0+(C).lag+P.lastOffset ≤ 19*((D).Be*ell); rw [zero_add,hπcast]; exact hCut)
    cut_range := ?_
    offsets_mod := fun role u x hx => (C).offsets_dvd α role u x hx
    offsets_span := ?_
    seed_overlap := (D).overlap
    right_slope := P.referenceBands.slope_nonneg
    same_markers := fun _ => rfl
    extra_inside := P.extra_inside
    outgoing := fun role u x hx => by
      change P.sources.SendWindows E 0 ((C).lag+x) role u
      simpa only [zero_add] using P.sendWindows E (s := 0) hLag₀ hx
    incoming := ?_
    local_fault := fun _ _ => Iff.rfl
    right_span := fun role u x y hn hx hy => (C).right_diameter α role hn u hx hy
    ordinary_span := fun j _ u x y hx hy => (C).main_diameter α j u hx hy
    extra_span := fun j u x y hx hy => (C).main_diameter α j u hx hy
    clock_ball := hBall
    main_net := hMain
    left_family := ?_
    extra_family := ?_
    ordinary_family := ?_
    nonempty_slot := ⟨.left,⟨0,(Q).B_pos⟩,P.offsets_nonempty _ _⟩ }
  · intro f f' he
    exact E.headFault_congr P.lastOffset_nonneg
      (hVisible.searches 0 (by simp [(S.scheme P (A)).nonneg])) he
      (hLoc (by simp [hH₀]) he)
  · intro f f' he
    exact (S.scheme P (A)).contact_congr (A) hVisible P.lastOffset_nonneg he
      (fun t ht => hLoc (by simpa only [sub_zero,scheme,hH] using ht) he)
  · intro v s
    exact (D).withoutContacts_norm_dvd α Norm hmod (C).lag ell N clock W P.localFault (TemplatePhases.adjustmentFn δ) v s
  · intro v s a
    change Norm.normalize (shift v a) (s+a) = Norm.normalize v s+a
    have hz : shift v a = shiftStream v (-a) := by funext x; simp [shift,shiftStream,sub_eq_add_neg]
    rw [hz,Norm.normalize_translate]
    simp
  · intro v w a
    change TemplatePhases.adjustmentFn δ (shift v a) (shift w a) =
      TemplatePhases.adjustmentFn δ v w
    exact TemplatePhases.adjustmentFn_translate δ v w (-a) (-a)
  · change Fintype.card M*(D).spacing ≤ (D).adjustLength
    unfold TerminalSizes.adjustLength
    change Fintype.card M*(D).spacing ≤ (D).spacing^2+(Q).monoidCard*(D).spacing
    rw [hCard]
    omega
  · change (C).earlyEnd+(D).adjustLength ≤ 19*π
    have := P.lastOffset_nonneg
    omega
  · apply P.fullWindows E hLag₀
    change 0+(C).lag+P.lastOffset ≤ N-11*π
    omega
  · intro role idx a ha
    obtain ⟨h₀,h₁⟩ := P.offsets_range ha
    have hGap := (C).gap_pos
    have hLg := P.lag_large
    change 0 < (C).lag+a ∧ (C).earlyEnd ≤ (C).lag+a ∧ (C).lag+a ≤ 19*π
    omega
  · intro a ha a' ha'
    obtain ⟨⟨r,u⟩,_,h₀⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨⟨r',u'⟩,_,h₁⟩ := Finset.mem_biUnion.mp ha'
    exact P.offsets_span h₀ h₁
  · intro r u k b hBlen
    change N-30*((D).Be*ell) ≤ b-k at hBlen
    rw [hπcast] at hBlen
    have hRead : k+P.lastOffset ≤ b := by omega
    refine ⟨⟨?_ ,?_⟩,P.offsets_nonempty r u,?_,?_,fun hr a ha => P.right_receiver hr ha hRead,?_,?_⟩
    · unfold tailWidth
      change k ≤ b-(N-30*((D).Be*ell))
      rw [hπcast]
      omega
    · unfold tailWidth
      change b-(N-30*((D).Be*ell)) ≤ b
      rw [hπcast]
      omega
    · change (D).adjustLength ≤ 2*((D).Be*ell)
      rw [hπcast]
      omega
    · intro a ha
      have ⟨h₀,h₁⟩ := P.allOffsets_range ha
      have hGap := (C).gap_pos
      have hV₀ := (D).head_visible Norm hmod (C).lag ell N clock W P.localFault (TemplatePhases.adjustmentFn δ)
        (s := k-(C).lag-a) (l := k) (b := b) (by
          change k ≤ k-(C).lag-a+(C).lag+P.lastOffset+P.lastOffset
          omega) (by omega)
      exact ⟨hV₀.search,hV₀.aux_left,hV₀.aux_right⟩
    · intro j hr a ha i hi
      subst r
      exact P.ordinary_receiver hi ha hRead
    · rintro ⟨j,rfl⟩ a ha
      exact P.extra_receiver ha hRead
  · intro f d hd he u
    change 19*((D).Be*ell) ≤ d at hd
    rw [hπcast] at hd
    exact P.leftFamily T E hCard (s := 0) (by omega) hLeft (by simpa only [zero_add,hLagSrc,PlacedOuter.localFault] using he) u
  · intro f d u hd hi hr hf he
    change 19*((D).Be*ell) ≤ d at hd
    rw [hπcast] at hd
    exact P.extraFamily T E hCard (s := 0) (by omega) u (hExtra u)
      (P.extra_of_not_fault hi (by simpa only [zero_add,hLagSrc,PlacedOuter.localFault] using hr) (by simpa only [zero_add,hLagSrc,PlacedOuter.localFault] using hf))
      (by simpa only [zero_add,hLagSrc,PlacedOuter.localFault] using he)
  · intro f d j u hd hi hr hf he
    change 19*((D).Be*ell) ≤ d at hd
    rw [hπcast] at hd
    exact P.ordinaryFamily T E hCard (s := 0) (by omega) j u (hOrd j u)
      (P.ordinary_of_not_fault hi (by simpa only [zero_add,hLagSrc,PlacedOuter.localFault] using hr) (by simpa only [zero_add,hLagSrc,PlacedOuter.localFault] using hf) j)
      (by simpa only [zero_add,hLagSrc,PlacedOuter.localFault] using he)

end EarlyScales

end StarHeight.Params
