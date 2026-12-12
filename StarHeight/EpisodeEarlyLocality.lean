module

public import StarHeight.EpisodeEarlyFrame
public import StarHeight.DeepPure

@[expose] public section

namespace StarHeight.Params

open scoped Classical

variable {α : Type*} {d : ℕ}

/-- Normalizing reaches a standard phase of the originating template. -/
theorem Normalization.normalize_idempotent (N : Normalization α d) (v : ℤ → α) (s : ℤ) :
    N.normalize v (N.normalize v s) = N.normalize v s := by
  by_cases hv : DeepCross.ShortPeriod d v
  · let w : ShortStream α d := ⟨v,hv⟩
    let c := w.template
    let p := w.phase+s
    let δ := N.offset c p
    have hs : N.normalize v s = s+δ := dite_eq_left hv
    rw [hs]
    apply N.normalize_of_standard w
    change (N.phase c).isStandard (w.phase+(s+δ))
    rw [←add_assoc]
    change (N.phase c).isStandard (p+δ)
    by_cases he : (N.phase c).isStandard p
    · have e : δ = 0 := ite_eq_left he
      simpa only [e,add_zero] using he
    · let W := N.phase c
      have h := Classical.choose_spec (W.adjustmentExists N.periodMod_pos N.endpointMod_pos c.period_pos
        (N.coprime c) N.lead p)
      have hδ : δ = (W.adjustmentExists N.periodMod_pos N.endpointMod_pos c.period_pos
        (N.coprime c) N.lead p).choose := ite_eq_right he
      have hz : p+δ ≡ W.choose p [ZMOD (c.period : ℤ)] := hδ ▸ h.2.2.2
      have hG : (Nat.gcd c.period N.endpointMod : ℤ) ∣ (c.period : ℤ) := by
        exact_mod_cast Nat.gcd_dvd_left c.period N.endpointMod
      have hSame := W.stable ((hz.of_dvd hG).trans (W.compatible p))
      exact Or.inr (hSame.symm ▸ hz)
  · simp only [Normalization.normalize,dite_eq_right hv]

end StarHeight.Params

namespace StarHeight.EarlyState

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers RightRegular
open EpisodeOuter EpisodeTerminal EpisodeEndpoint
open scoped Classical

variable {α M W : Type*} [Monoid M] [Fintype M] [AddCommGroup W] {g B : ℕ} [NeZero g]
  {S : Sources α g B} {T : FreeMonoid α →* M} {E : Parameters α W}
  {C : ClockTests (Tag M g B) W} {β : (Fin g → Entry M) → V M}

/-- Read products in the known part of the episode, from the early boundary to
an endpoint of the correction. -/
theorem diagonal_congr {f f' : ℤ → α} {s l b u : ℤ} (hB : 0 < B)
    (hV : S.SuffixWindows E s l b) (ho : S.AnchorOrder s u) (hu : u ≤ b)
    (he : AgreesOn f f' l b) :
    diagonal (S.plan T E) T β f s u = diagonal (S.plan T E) T β f' s u := by
  obtain ⟨_,hpred,hanchor⟩ := S.suffix_reads T E hB hV he
  unfold diagonal
  rw [← hanchor]
  cases ha : (S.plan T E).mainAnchors f s with
  | none => rfl
  | some a =>
    obtain ⟨hm,h0,h1⟩ := S.anchors_order T E hB ho a ha
    have hL (i : Fin (g+1)) : l ≤ a i := (hV.early.1.trans h0).trans (hm (Fin.zero_le i))
    have hR (i : Fin (g+1)) : a i ≤ b := (hm (Fin.le_last i)).trans (h1.trans hu)
    have hp : (fun i : Fin g => product T f (a i.castSucc) (a i.succ)) =
        fun i => product T f' (a i.castSucc) (a i.succ) :=
      funext (fun i => product_congr_in_bounds T he (hL _) (hR _))
    simp only [Plan.products,hpred,hp,product_congr_in_bounds T he (hL _) hu]

theorem outerCorrection_congr {f f' : ℤ → α} {s l b d Q : ℤ} (hB : 0 < B)
    (hV : S.SuffixWindows E s l b) (ho : S.AnchorOrder s d) (hd : d ≤ b)
    (he : AgreesOn f f' l b) :
    outerCorrection (S.plan T E) T E C β f s d Q = outerCorrection (S.plan T E) T E C β f' s d Q := by
  unfold outerCorrection
  cases C.offChoice (E.clock (Q-(S.plan T E).referenceOrigin s)) with
  | none => exact diagonal_congr hB hV ho hd he
  | some tags =>
    obtain ⟨hback,_,_⟩ := S.suffix_reads T E hB hV he
    have heq : product T f (s+(S.plan T E).earlyEnd) d = product T f' (s+(S.plan T E).earlyEnd) d :=
      product_congr_in_bounds T he hV.early.1 hd
    cases tags
    simp only [hback,heq]

theorem sigma_congr {f f' : ℤ → α} {s l b u : ℤ} (hB : 0 < B)
    (hV : S.SuffixWindows E s l b) (hr : E.evaluate f s = E.evaluate f' s)
    (ho : S.AnchorOrder s ((E.evaluate f s).ending-tailWidth E))
    (hl : l ≤ (E.evaluate f s).ending-tailWidth E)
    (hd : (E.evaluate f s).ending-tailWidth E ≤ b) (hu : u ≤ b)
    (he : AgreesOn f f' l b) :
    sigma (S.plan T E) T E C β f s u = sigma (S.plan T E) T E C β f' s u := by
  dsimp only [sigma]
  rw [← hr]
  split_ifs
  · rw [product_congr_in_bounds T he hl hu,outerCorrection_congr hB hV ho hd he]
  · rfl

theorem standard_completion_restart {f v : ℤ → α} {base q : ℤ} (H : E.Bounds)
    (hη : E.η (complete f v q) base = none)
    (hSeed : E.seed (complete f v q) (E.center base) = some v)
    (hStd : E.normalize v base = base) (hCenter : E.center base ≤ q) (hDis : f q ≠ v q)
    (hLate : E.scale.restartLength-19*E.scale.width ≤ q-base) :
    (E.evaluate (complete f v q) base).regular = false := by
  have hFirst : MarkerSearch.FirstAfter {i | complete f v q i ≠ v i} (E.center base) q := by
    refine ⟨by simpa using hDis,hCenter,?_⟩
    intro j hj _
    by_contra! h
    exact hj (complete_before f v h)
  have hUp := DeepTracking.upper_lt H (q-base)
  have hLow := DeepActual.lower_lt_two_before_upper H (q-base)
  have hπ := H.width_pos
  have hu : ¬ q-base < E.scale.upper ((q-base)%E.scale.modulus) := by omega
  have hl : ¬ q-base < E.scale.lower ((q-base)%E.scale.modulus) := by omega
  have he : E.scale.unmarkedEnd base q = none := by simp [Scale.unmarkedEnd,hl,hu]
  unfold Parameters.evaluate Parameters.unmarked
  simp only [hη,hSeed,hStd,Parameters.nextMismatch,
    DeepCross.first_mismatch_from_disagreement hFirst]
  split_ifs <;> simp [he,Parameters.restart]

/-- A completed pure head has no terminal marker. Its first disagreement is
at the splice when the supplied continuation and the suffix differ there. -/
theorem completion_head {f v : ℤ → α} {base q l : ℤ}
    (hV : E.searches.Visible l q (E.center base)) (hShort : DeepCross.ShortPeriod E.searches.d v)
    (hDis : f q ≠ v q) (hCut : q-base < E.scale.stop) :
    E.η (complete f v q) base = none ∧ E.ζ (complete f v q) base = none ∧
    E.seed (complete f v q) (E.center base) = some v ∧
    E.nextMismatch (complete f v q) v (E.center base) base = some q := by
  have ha : AgreesOn (complete f v q) v l q := fun i _ hi => complete_before f v hi
  obtain ⟨hη,hζ⟩ := DeepPure.physical_terminal_returns hShort hV ha
  refine ⟨hη,hζ,E.seed_spec.mpr ⟨hShort,fun i hi hi' => ha i (hV.2.2.1.trans hi) (hi'.trans_le hV.2.2.2)⟩,?_⟩
  refine MarkerSearch.search_some.mpr ⟨⟨by simpa using hDis,by have := hV.2.2.2;omega,?_⟩,by omega⟩
  intro i hi _
  by_contra! hn
  exact hi (complete_before f v hn)

theorem completedCorrection_formula {f v : ℤ → α} {base q l : ℤ}
    (hV : E.searches.Visible l q (E.center base)) (hShort : DeepCross.ShortPeriod E.searches.d v)
    (hStd : E.normalize v base = base) (hDis : f q ≠ v q) (hCut : q-base < E.scale.stop) :
    completedCorrection (S.plan T E) T E C β f v base q =
      match E.scale.unmarkedEnd base q with
      | none => 0
      | some b => action M (product T (complete f v q) (b-tailWidth E) (base+40*E.scale.width))
          (outerCorrection (S.plan T E) T E C β (complete f v q) base (b-tailWidth E)
            (E.adjustedAnchor (complete f v q) v q)) := by
  obtain ⟨hη,hζ,hSeed,hQ⟩ := completion_head hV hShort hDis hCut
  cases h : E.scale.unmarkedEnd base q <;>
    simp [completedCorrection,sigma,Parameters.evaluate,Parameters.unmarked,Parameters.restart,hη,hζ,hSeed,hStd,hQ,h]


theorem completedCorrection_late {f v : ℤ → α} {base q l : ℤ} (H : E.Bounds)
    (hV : E.searches.Visible l q (E.center base)) (hShort : DeepCross.ShortPeriod E.searches.d v)
    (hStd : E.normalize v base = base) (hDis : f q ≠ v q)
    (hLate : E.scale.restartLength-19*E.scale.width ≤ q-base) :
    completedCorrection (S.plan T E) T E C β f v base q = 0 := by
  have ha : AgreesOn (complete f v q) v l q := fun i _ hi => complete_before f v hi
  have hη : E.η (complete f v q) base = none := (DeepPure.physical_terminal_returns hShort hV ha).1
  have hv : E.seed (complete f v q) (E.center base) = some v :=
    E.seed_spec.mpr ⟨hShort,fun i hi hi' => ha i (hV.2.2.1.trans hi) (hi'.trans_le hV.2.2.2)⟩
  have hc : E.center base ≤ q := by have := hV.2.2.2; omega
  have hr := standard_completion_restart H hη hv hStd hc hDis hLate
  simp [completedCorrection,sigma,hr]


theorem completedCorrection_zero {f v : ℤ → α} {base q : ℤ}
    (h : (E.evaluate (complete f v q) base).regular = false) :
    completedCorrection (S.plan T E) T E C β f v base q = 0 := by simp [completedCorrection,sigma,h]

theorem completedCorrection_middle {f v : ℤ → α} {base q l b : ℤ} (hB : 0 < B)
    (h : AgreesOn f v l q) (hV : S.SuffixWindows E base l b)
    (hr : E.evaluate f base = E.evaluate (complete f v q) base)
    (ho : S.AnchorOrder base ((E.evaluate f base).ending-tailWidth E))
    (hl : l ≤ (E.evaluate f base).ending-tailWidth E)
    (hd : (E.evaluate f base).ending-tailWidth E ≤ b) (hu : base+40*E.scale.width ≤ b) :
    completedCorrection (S.plan T E) T E C β f v base q =
      sigma (S.plan T E) T E C β f base (base+40*E.scale.width) :=
  (sigma_congr hB hV hr ho hl hd hu (complete_agrees h)).symm

/-- A completion supplies every letter before its disagreement, regardless of
where the visible receiver window begins. -/
theorem complete_window {f f' v : ℤ → α} {l l' b q : ℤ} (hq : l ≤ q)
    (he : AgreesOn f f' l b) : AgreesOn (complete f v q) (complete f' v q) l' b := by
  intro j _ hj
  by_cases h : j < q
  · rw [complete_before f v h,complete_before f' v h]
  · have h' := le_of_not_gt h
    rw [complete_after f v h',complete_after f' v h']
    exact he j (hq.trans h') hj

theorem completedCorrection_congr {f f' v : ℤ → α} {base q l l' b : ℤ} (hB : 0 < B)
    (hq : l ≤ q) (he : AgreesOn f f' l b) (hV : S.SuffixWindows E base l' b)
    (hr : E.evaluate (complete f v q) base = E.evaluate (complete f' v q) base)
    (ho : S.AnchorOrder base ((E.evaluate (complete f v q) base).ending-tailWidth E))
    (hl : l' ≤ (E.evaluate (complete f v q) base).ending-tailWidth E)
    (hd : (E.evaluate (complete f v q) base).ending-tailWidth E ≤ b) (hu : base+40*E.scale.width ≤ b) :
    completedCorrection (S.plan T E) T E C β f v base q =
      completedCorrection (S.plan T E) T E C β f' v base q :=
  sigma_congr hB hV hr ho hl hd hu (complete_window hq he)

theorem completedCorrection_congr_at_end {f f' v : ℤ → α} {base q l l' b : ℤ}
    (H : E.Bounds) (hB : 0 < B) (hAdj : (E.adjustLength : ℤ) ≤ 2*E.scale.width)
    (hV : E.searches.Visible l' q (E.center base)) (hShort : DeepCross.ShortPeriod E.searches.d v)
    (hStd : E.normalize v base = base) (hDis : f q ≠ v q)
    (hlo : E.scale.restartLength - 22*E.scale.width ≤ q-base) (hhi : q-base < E.scale.stop)
    (hEnd : b = q+15*E.scale.width) (hEarly : l ≤ q) (he : AgreesOn f f' l b)
    (hS : S.SuffixWindows E base l' b) (ho : S.AnchorOrder base (b-tailWidth E))
    (hl : l' ≤ b-tailWidth E) (hd : b-tailWidth E ≤ b) (hu : base+40*E.scale.width ≤ b) :
    completedCorrection (S.plan T E) T E C β f v base q =
      completedCorrection (S.plan T E) T E C β f' v base q := by
  have hπ := H.width_pos E
  have hDiff : f' q ≠ v q := he q hEarly (by omega) ▸ hDis
  rw [completedCorrection_formula hV hShort hStd hDis hhi,completedCorrection_formula hV hShort hStd hDiff hhi]
  have hL := DeepActual.lower_lt_two_before_upper H (q-base)
  have hb : ¬ q-base < E.scale.lower ((q-base)%E.scale.modulus) := by omega
  by_cases hu' : q-base < E.scale.upper ((q-base)%E.scale.modulus)
  · have hE : E.scale.unmarkedEnd base q = some b := by simp [Scale.unmarkedEnd,hb,hu',hEnd]
    rw [hE]
    have hag : AgreesOn (complete f v q) (complete f' v q) l' b := complete_window hEarly he
    have hq' : AgreesOn (complete f v q) (complete f' v q) q (q+E.adjustLength) :=
      fun i hi hi' => by
        rw [complete_after f v hi,complete_after f' v hi]
        exact he i (hEarly.trans hi) (by omega)
    have hAnchor : E.adjustedAnchor (complete f v q) v q = E.adjustedAnchor (complete f' v q) v q := by
      simp only [Parameters.adjustedAnchor,E.adjustmentSeed_congr hq']
    have hCorr := outerCorrection_congr (T := T) (C := C) (β := β) hB hS ho hd hag
      (Q := E.adjustedAnchor (complete f v q) v q)
    simp only [product_congr_in_bounds T hag hl hu,←hAnchor,hCorr]
  · simp [Scale.unmarkedEnd,hb,hu']


set_option maxHeartbeats 800000 in
theorem rho_congr {f f' : ℤ → α} {s : ℤ} (hr : E.evaluate f s = E.evaluate f' s)
    (h : ∀ v q, (E.evaluate f s).seed = some v → (E.evaluate f s).disagreement = some q →
      (E.evaluate f s).ending = q+15*E.scale.width →
      E.scale.restartLength-22*E.scale.width ≤ q-(E.evaluate f s).base →
      q-(E.evaluate f s).base < E.scale.stop →
        completedCorrection (S.plan T E) T E C β f v (E.evaluate f s).base q =
        completedCorrection (S.plan T E) T E C β f' v (E.evaluate f s).base q) :
    rho (S.plan T E) T E C β f s = rho (S.plan T E) T E C β f' s := by
  dsimp only [rho]
  rw [← hr]
  cases hv : (E.evaluate f s).seed <;> cases hq : (E.evaluate f s).disagreement <;> try rfl
  rename_i v q
  dsimp only
  split_ifs with hBand
  · exact h v q hv hq hBand.1 hBand.2.1 hBand.2.2
  · rfl

theorem commonTail_congr {f f' : ℤ → α} {s l b : ℤ} (hr : E.evaluate f s = E.evaluate f' s)
    (hρ : rho (S.plan T E) T E C β f s = rho (S.plan T E) T E C β f' s)
    (hl : l ≤ (E.evaluate f s).base+40*E.scale.width) (hb : (E.evaluate f s).ending ≤ b)
    (he : AgreesOn f f' l b) : commonTail (S.plan T E) T E C β f s = commonTail (S.plan T E) T E C β f' s := by
  simp only [commonTail,←hr,←hρ,product_congr_in_bounds T he hl hb]

theorem familyOne_congr {f f' : ℤ → α} {s l b : ℤ} (hB : 0 < B)
    (hV : S.SuffixWindows E s l b) (hr : E.evaluate f s = E.evaluate f' s)
    (ho : S.AnchorOrder s ((E.evaluate f s).ending-tailWidth E))
    (hl : l ≤ (E.evaluate f s).ending-tailWidth E)
    (hd : (E.evaluate f s).ending-tailWidth E ≤ b) (hu : (E.evaluate f s).base+40*E.scale.width ≤ b)
    (he : AgreesOn f f' l b)
    (hρ : rho (S.plan T E) T E C β f s = rho (S.plan T E) T E C β f' s)
    (hTail : commonTail (S.plan T E) T E C β f s = commonTail (S.plan T E) T E C β f' s) :
    familyOne (S.plan T E) T E C β f s = familyOne (S.plan T E) T E C β f' s := by
  have hσ := sigma_congr (T := T) (C := C) (β := β) hB hV hr ho hl hd hu he
  have hp : product T f (s+(S.plan T E).earlyEnd) ((E.evaluate f s).base+40*E.scale.width) =
      product T f' (s+(S.plan T E).earlyEnd) ((E.evaluate f s).base+40*E.scale.width) :=
    product_congr_in_bounds T he hV.early.1 hu
  simp only [familyOne,← hr,← hρ,←hσ,hTail,hp]

theorem familyTwo_congr {f f' : ℤ → α} {s l b : ℤ} (hB : 0 < B)
    (hV : S.SuffixWindows E s l b) (hr : E.evaluate f s = E.evaluate f' s)
    (ho : S.AnchorOrder s ((E.evaluate f s).ending-tailWidth E))
    (hl : l ≤ (E.evaluate f s).ending-tailWidth E)
    (hd : (E.evaluate f s).ending-tailWidth E ≤ b) (hu : (E.evaluate f s).ending ≤ b)
    (he : AgreesOn f f' l b) :
    familyTwo (S.plan T E) T E C β f s = familyTwo (S.plan T E) T E C β f' s := by
  have hσ := sigma_congr (T := T) (C := C) (β := β) hB hV hr ho hl hd hu he
  have hp : product T f (s+(S.plan T E).earlyEnd) (E.evaluate f s).ending =
      product T f' (s+(S.plan T E).earlyEnd) (E.evaluate f s).ending := product_congr_in_bounds T he hV.early.1 hu
  simp only [familyTwo,←hr,←hσ,hp]

set_option maxHeartbeats 900000 in
theorem atContact_congr {f f' : ℤ → α} {s h l b : ℤ} (hB : 0 < B)
    (hV : S.SuffixWindows E s l b) (hr : E.evaluate f h = E.evaluate f' h)
    (hη : E.η f h = E.η f' h) (hu : (E.evaluate f h).base+40*E.scale.width ≤ b)
    (ho : S.AnchorOrder s ((E.evaluate f h).base+40*E.scale.width)) (he : AgreesOn f f' l b)
    (hTail : commonTail (S.plan T E) T E C β f h = commonTail (S.plan T E) T E C β f' h) :
    atContact (S.plan T E) T E C β f s h = atContact (S.plan T E) T E C β f' s h := by
  have hDiag := diagonal_congr (T := T) (β := β) hB hV ho hu he
  have hp : product T f (s+(S.plan T E).earlyEnd) ((E.evaluate f h).base+40*E.scale.width) =
      product T f' (s+(S.plan T E).earlyEnd) ((E.evaluate f h).base+40*E.scale.width) :=
    product_congr_in_bounds T he hV.early.1 hu
  simp only [atContact,hTail]
  apply congrArg (fun front => Frame.mk front (commonTail (S.plan T E) T E C β f' h))
  funext m
  simp only [contactFront,←hr,←hη,←hDiag,hp]


end StarHeight.EarlyState
