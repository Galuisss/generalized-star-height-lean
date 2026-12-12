module

public import StarHeight.EpisodeEarlyFine
public import StarHeight.EpisodeEarlyRead

@[expose] public section

namespace StarHeight.EarlyPlan.Program

open OAI.GeneralizedStarHeight LocalMarkers WordIntervals RightRegular
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeDeep DeepExclusion DeepFilter DeepRounding EpisodeOuter EarlyState
open scoped Classical

variable {α W M ι : Type*} [Monoid M] [Fintype M] [AddCommGroup W]
  {g K r d N : ℕ} (P : Program α W M g K r d N)

/-- The size conditions for reading a small continuation at an early cut. -/
structure ExclusionSizes (M₀ : ℕ) (preliminary : ℤ) where
  headLength : ℤ
  early : P.I ≤ P.E.scale.width
  origin : ∀ a ∈ P.S.positions, 0 ≤ a ∧ a ≤ P.I
  center : ∀ s, s+P.I ≤ P.E.center s ∧ P.E.center s ≤ s+headLength
  headShort : 100*headLength < 66*P.E.scale.restartLength
  headPure : ∀ f v s, DeepCross.ShortPeriod d v → AgreesOn f v (s+P.I) (s+headLength) →
    ¬ P.E.headFault f s ∧ P.E.η f s = none ∧ P.E.seed f (P.E.center s) = some v
  standard : ∀ v s, DeepCross.ShortPeriod d v → P.E.normalize v s = s
  seedOverlap : (d : ℤ)^2+P.I ≤ M₀
  adjust : 0 < P.E.adjustLength ∧ (P.E.adjustLength : ℤ) ≤ 2*P.E.scale.width
  restart : 60*P.E.scale.width ≤ P.E.scale.restartLength
  length : P.I+max (M₀:ℤ) preliminary ≤ P.E.scale.restartLength-11*P.E.scale.width

theorem ExclusionSizes.window {M₀ : ℕ} {preliminary : ℤ}
    (H : P.ExclusionSizes M₀ preliminary) (f : ℤ → α) (s p : ℤ) (hp : p ∈ P.S.positions) :
    s+p+max (M₀:ℤ) preliminary ≤ (P.E.evaluate f s).ending := by
  have h := H.length
  have hp' := (H.origin p hp).2
  have hLen := (P.E.length_bounds P.geometry.bounds f s).1
  omega

set_option maxHeartbeats 700000 in
/-- Along a prefix admitting a small template, the required early episodes
have a common early disagreement. A late disagreement would be middle. -/
theorem ExclusionSizes.first_short {M₀ : ℕ} {preliminary : ℤ}
    (H : P.ExclusionSizes M₀ preliminary) {f v : ℤ → α} {s p : ℤ}
    (hs : P.CanFinish f s) (hp : p ∈ P.S.positions) (hv : ShortContinuation d M₀ f (s+p) v) :
    ∃ q, MarkerSearch.FirstAfter {i | f i ≠ v i} (s+p) q ∧
      100*(q-(s+p)) < 66*P.E.scale.restartLength ∧ q+P.E.adjustLength ≤ (P.E.evaluate f s).ending := by
  have hp' := H.origin p hp
  have hcenter := H.center s
  have hI := H.early
  have hL := H.restart
  have hAdj := H.adjust.2
  have hLen := (P.E.length_bounds P.geometry.bounds f s).1
  have hShort := H.headShort
  have hπ := P.geometry.bounds.width_pos
  have hFinish (q : ℤ) (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (s+p) q)
      (hh : 100*(q-(s+p)) < 66*P.E.scale.restartLength) :
      ∃ q, MarkerSearch.FirstAfter {i | f i ≠ v i} (s+p) q ∧
        100*(q-(s+p)) < 66*P.E.scale.restartLength ∧ q+P.E.adjustLength ≤ (P.E.evaluate f s).ending :=
    ⟨q,hq,hh,by omega⟩
  rcases MarkerSearch.search_some_or_none {i | f i ≠ v i} (s+p) (s+H.headLength-1) with hn | ⟨q,hq,hq'⟩
  · have hpure : AgreesOn f v (s+p) (s+H.headLength) := fun i hi hi' => by
      by_contra hh
      exact hn i hh hi (by omega)
    have hPre : AgreesOn f v (s+P.I) (s+H.headLength) := fun i hi hi' => hpure i (by omega) hi'
    obtain ⟨hHead,hη,hSeed⟩ := H.headPure f v s hv.1 hPre
    have hex : P.E.exceptional f s := (hs.1.resolve_left hHead).1.1
    have hNorm := H.standard v s hv.1
    obtain ⟨q,b,hq,hb,hDis,hEnd,_⟩ := DeepKeep.unmarked_regular_data hη hSeed hex.1
    have hf := (mismatch_found hq).1
    have hFirst : MarkerSearch.FirstAfter {i | f i ≠ v i} (s+p) q := by
      refine ⟨hf.1,by have := hf.2.1; omega,?_⟩
      intro i hi hi'
      by_cases h : P.E.center s ≤ i
      · exact hf.2.2 i hi h
      · exact (hi (hpure i hi' (by omega))).elim
    have hshort : 100*(q-(s+p)) < 66*P.E.scale.restartLength := by
      by_contra! h
      apply hs.2
      have hpure' : AgreesOn f v (s+P.I) q := fun i hi hi' => by
        by_contra hn
        exact (not_le.mpr hi') (hFirst.2.2 i hn (by omega))
      have hNear : DeepHead.Near P.E v P.Δ s := by
        refine ⟨0,⟨p,hp,p,hp,by simp⟩,?_⟩
        simpa only [sub_zero] using hNorm
      exact ⟨hex,hη,v,q,hSeed,hDis,by rw [hNorm]; omega,hNear,hpure'⟩
    exact hFinish q hFirst hshort
  · exact hFinish q hq (by omega)

theorem ExclusionSizes.same_first {M₀ : ℕ} {preliminary : ℤ}
    (H : P.ExclusionSizes M₀ preliminary) {f v v' : ℤ → α} {s p p' q q' : ℤ}
    (hp : p ∈ P.S.positions) (hp' : p' ∈ P.S.positions)
    (hv : ShortContinuation d M₀ f (s+p) v) (hv' : ShortContinuation d M₀ f (s+p') v')
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (s+p) q)
    (hq' : MarkerSearch.FirstAfter {i | f i ≠ v' i} (s+p') q') : v=v' ∧ q=q' := by
  have h₀ := H.origin p hp
  have h₁ := H.origin p' hp'
  have hh := H.seedOverlap
  have hnear : |s+p-(s+p')| ≤ P.I := abs_le.mpr ⟨by omega,by omega⟩
  obtain rfl := short_continuations_equal hv hv' (by omega)
  have hmin (a b x : ℤ) (hGap : |a-b| ≤ P.I) (hSeed : ShortContinuation d M₀ f a v)
      (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} a x) : b ≤ x := by
    by_contra! hn
    have h := (abs_le.mp hGap).1
    exact hq.1 (hSeed.2 x hq.2.1 (by have := sq_nonneg (d:ℤ); omega))
  have h := hmin (s+p) (s+p') q hnear hv hq
  have h' := hmin (s+p') (s+p) q' (by rwa [abs_sub_comm]) hv' hq'
  exact ⟨rfl,le_antisymm (hq.2.2 q' hq'.1 h') (hq'.2.2 q hq.1 h)⟩

/-- Spacing and clock conditions for the exclusions at an early receiver. -/
structure ExclusionCounts (J : Finset ι) (X : Positions ι) (oneSided : (ℤ → α) → ℤ → Prop)
    (D A : ℤ) (clockCap : ℕ) : Prop where
  preliminary : ∀ f s a (Q : Finset ℤ), (∀ p ∈ Q, P.S.hasKey a p) →
    (Q.filter (fun p => oneSided f (s+p))).card ≤ 1
  clock : ∀ x, (P.S.positions.filter fun p => ∃ i ∈ J, ∃ c, (c=0 ∨ c=X.clockCorrection i) ∧
    P.E.clock (x-p+X.offset i+c-P.E.lag) ∈ P.E.badClock).card ≤ clockCap
  stride : P.I+2*D < P.E.scale.stride
  residue : ∀ p ∈ P.S.positions, ∀ q ∈ P.S.positions, p ≡ q [ZMOD P.E.scale.modulus] → p=q
  shift : ∀ i ∈ J, |X.roundShift i| ≤ A
  shift_nonneg : 0 ≤ A
  separated : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ¬ CloseMod P.E.scale.stride (2*(D+A)+P.I) (X.offset i-X.offset j)
  enough : clockCap+3 ≤ K

set_option maxHeartbeats 1000000 in
/-- Each certificate loses at most one preliminary position, the bounded
number of bad clock positions, and two positions to fine rounding. -/
theorem reject_count {J : Finset ι} {X : Positions ι} {oneSided : (ℤ → α) → ℤ → Prop}
    {M₀ clockCap : ℕ} {preliminary D A : ℤ}
    (H : P.ExclusionSizes M₀ preliminary) (G : P.ExclusionCounts J X oneSided D A clockCap)
    (f : ℤ → α) (s : ℤ) (hs : P.CanFinish f s) (a : Key M g) (Q : Finset ℤ)
    (hQ : ∀ p ∈ Q, P.S.hasKey a p) :
    (Q.filter (P.rejected (allow P.E J X oneSided d M₀ preliminary D) f s)).card ≤ K := by
  let left := Q.filter (fun p => oneSided f (s+p))
  have hLeft : left.card ≤ 1 := G.preliminary f s a Q hQ
  have hp (p : ℤ) (h : p ∈ Q) : p ∈ P.S.positions := (hQ p h).choose
  by_cases hSmall : ∃ p ∈ Q, ∃ v, ShortContinuation d M₀ f (s+p) v
  · obtain ⟨p,hp₀,v,hv⟩ := hSmall
    obtain ⟨q,hq,_,_⟩ := ExclusionSizes.first_short P H hs (hp p hp₀) hv
    let z := P.E.adjustedAnchor f v q-s
    let clockBad := Q.filter (fun p' => ∃ i ∈ J, ∃ c, (c=0 ∨ c=X.clockCorrection i) ∧
      P.E.clock (z-p'+X.offset i+c-P.E.lag) ∈ P.E.badClock)
    let fineBad := Q.filter (fun p' => ∃ i ∈ J, ∃ a' b' : ℤ,
      ((a'=0 ∧ b'=0) ∨ (a'=X.roundShift i ∧ b'=X.roundResidue i)) ∧ Fine P.E.scale D (q-s-p'+X.offset i) a' b')
    have hClock : clockBad.card ≤ clockCap := by
      apply (Finset.card_le_card (t := P.S.positions.filter _ ) ?_).trans (G.clock z)
      intro i hi
      exact Finset.mem_filter.mpr ⟨hp i (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩
    have H₀ : P.E.Bounds := P.geometry.bounds
    have hm : 0 < P.E.scale.modulus := P.E.same_modulus ▸ P.E.searches.B_pos
    have hFine : fineBad.card ≤ 2 := by
      apply fine_loss_count P.E.scale J X Q D P.I A (q-s) hm H₀.width _ G.stride _ G.shift G.shift_nonneg G.separated
      · intro p' hp' p'' hp''
        have h₁ := H.origin p' (hp p' hp')
        have h₂ := H.origin p'' (hp p'' hp'')
        exact abs_le.mpr ⟨by omega,by omega⟩
      · intro p' hp' p'' hp''
        exact G.residue p' (hp p' hp') p'' (hp p'' hp'')
    have hIncl : Q.filter (P.rejected (allow P.E J X oneSided d M₀ preliminary D) f s) ⊆
        (left ∪ clockBad) ∪ fineBad := by
      intro p' hp'
      obtain ⟨hp',hRej⟩ := Finset.mem_filter.mp hp'
      by_contra! hn
      have hLeft' : ¬ oneSided f (s+p') := fun h => hn (Finset.mem_union.mpr
        (Or.inl (Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hp',h⟩)))))
      have hClock' : p' ∉ clockBad := fun h => hn (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (.inr h))))
      have hFine' : p' ∉ fineBad := fun h => hn (Finset.mem_union.mpr (Or.inr h))
      apply hRej
      refine ⟨ExclusionSizes.window P H f s p' (hp p' hp'),hLeft',?_⟩
      by_cases hSeed : ∃ u, ShortContinuation d M₀ f (s+p') u
      · obtain ⟨u,hu⟩ := hSeed
        obtain ⟨q',hq',hshort,hread⟩ := ExclusionSizes.first_short P H hs (hp p' hp') hu
        obtain ⟨rfl,rfl⟩ := ExclusionSizes.same_first P H (hp p hp₀) (hp p' hp') hv hu hq hq'
        refine .small v q hu hq' hshort hread ?_ ?_
        · intro i hi c hc hb
          apply hClock'
          refine Finset.mem_filter.mpr ⟨hp',i,hi,c,hc,?_⟩
          simpa only [z,sub_add_eq_sub_sub] using hb
        · intro i hi a' b' hab hb
          apply hFine'
          refine Finset.mem_filter.mpr ⟨hp',i,hi,a',b',hab,?_⟩
          simpa only [sub_add_eq_sub_sub] using hb
      · exact .noSmall (fun v hv => hSeed ⟨v,hv⟩)
    have hU := Finset.card_union_le (left ∪ clockBad) fineBad
    have hV := Finset.card_union_le left clockBad
    have hK := G.enough
    exact (Finset.card_le_card hIncl).trans (by omega)
  · have hIncl : Q.filter (P.rejected (allow P.E J X oneSided d M₀ preliminary D) f s) ⊆ left := by
      intro p hp'
      obtain ⟨hp',hRej⟩ := Finset.mem_filter.mp hp'
      refine Finset.mem_filter.mpr ⟨hp',?_⟩
      by_contra hn
      exact hRej ⟨ExclusionSizes.window P H f s p (hp p hp'),hn,.noSmall (fun v hv => hSmall ⟨p,hp',v,hv⟩)⟩
    have hK := G.enough
    exact (Finset.card_le_card hIncl).trans (by omega)


variable {j B : ℕ} [NeZero j]
  {S : Sources α j B} {C : ClockTests (Tag M j B) W} {β : (Fin j → Entry M) → V M}

/-- Assemble the early reading and coverage law from the constructed frames,
window schedule, and three finite rejection counts. -/
theorem earlyLaw_of_windows {J : Finset ι} {X : Positions ι} {oneSided : (ℤ → α) → ℤ → Prop}
    {M₀ clockCap : ℕ} {preliminary D A : ℤ} (F : FrameWindows P S)
    (H : P.ExclusionSizes M₀ preliminary) (G : P.ExclusionCounts J X oneSided D A clockCap)
    (hCov : P.E.Covariant) (hSlope : 0 ≤ S.references.rightSlope)
    (hFrames : P.F = frame (S.plan P.T P.E) P.T P.E C β P.contactOrigin)
    (hOneShift : ∀ f t a, oneSided (StreamShift.shift f a) (t+a) ↔ oneSided f t)
    (hOneRead : ∀ f f' t, AgreesOn f f' t (t+preliminary) → (oneSided f t ↔ oneSided f' t))
    (hPositive : 0 < d) (hSmall : P.SmallWindows)
    (hTable : ∀ ψ, ShiftTableProperty g (ObservedInner.table ψ) (P.β ψ))
    (hCount : ∀ f s, (P.S.rivals P.A f s).card ≤ K)
    (hWitness : ∀ f s, P.A.headFault f s → ∃ i, (P.S.band i).Hit f s)
    (hGap : ∀ i, 5*P.S.H+1 < (P.S.band i).d) :
    P.EarlyLaw (allow P.E J X oneSided d M₀ preliminary D) where
  positive := hPositive
  small := hSmall
  read := {
    covariant := hCov
    windows := F.contest
    before f t := by
      have h := (P.E.length_bounds P.geometry.bounds f t).1
      have hπ := P.geometry.bounds.width_pos
      have hI := H.early
      have hL := H.restart
      change 0 < P.E.scale.width at hπ
      omega
    frame_shift f t z := by
      rw [hFrames]
      exact frame_translate hCov (by exact_mod_cast F.modulus) hSlope P.contactOrigin f t z
        (P.contactOrigin_translate hCov f t z)
    frame_read f f' t k ht ha he := P.frame_read_of_windows S C β F hFrames ht ha he
    allow_shift f k b z h := allow_translate hCov.adjust z (hOneShift f k z) h
    allow_read f f' k b he h := allow_congr he H.adjust.1 (hOneRead f f' k) h }
  table := hTable
  count := hCount
  witness := hWitness
  gap := hGap
  reject := P.reject_count H G

/-- The program's actual frame law on skipped words follows once its physical
parse belongs to the finite episode code. -/
theorem frameLaw_of_windows [Nonempty α] (F : FrameWindows P S)
    (R : WordReads (S.plan P.T P.E) P.T P.E C β)
    (hCov : P.E.Covariant) (hSlope : 0 ≤ S.references.rightSlope)
    (hFrames : P.F = frame (S.plan P.T P.E) P.T P.E C β P.contactOrigin)
    (hShift : P.shift = R.shift (P.restartShift S C β)) (hEarly : 0 ≤ S.earlyEnd)
    (hSlots : ∃ p ∈ P.S.positions, 0 ≤ p) (hLag : S.lag = P.E.lag)
    (hWide : (P.E.searches.B-1)*P.E.searches.S+P.S.H ≤ 2*P.E.searches.d)
    (hGood : ∀ z ∉ P.E.badClock, C.offChoice z = none)
    {f : ℤ → α} {s : ℤ} (hw : piece f s (P.run.next f s) ∈ R.code.episodes) : P.FrameLaw f s := by
  intro m x
  have hf : Realizes (piece f s (P.run.next f s)) s f := realizes_segment f s _
  refine P.frame_eq_act S C β R hCov (by exact_mod_cast F.modulus) hSlope hFrames hShift F.early
    ⟨hEarly,F.early_le⟩ F.restart hw (fun t ht hm => P.marked_frame_conditions S C β F hLag hWide hGood ht hm)
    (fun h f' hf' => ?_) m x
  have hClass := (R.actual_at hCov hw hf).2
  exact P.restart_word_frame_read S C β F hSlots R ⟨hw,hClass.symm.trans h⟩ hf'


end StarHeight.EarlyPlan.Program
