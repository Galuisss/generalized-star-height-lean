module

public import StarHeight.DeepPhysicalStop

@[expose] public section

namespace StarHeight.DeepPhysical

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint
open DeepHead DeepCross DeepStop DeepTracking DeepActual DeepCoverage DeepFilter DeepReceiver
open scoped Computability

variable {α V ι : Type*} [AddCommGroup V]
variable {A : Parameters α V} {f v : ℤ → α} {origin s q e : ℤ}
variable {offset I : ℤ} {Δ : Set ℤ} {legal : (ℤ → α) → ℤ → Prop}
variable {contact : Option ℤ} {middle : Bool}

/-- The coverage stopping choice gives an actual word from the common
padding language, with every block at the sending phase. -/
theorem disagreement_coverage_with_padding (B : A.Bounds)
    (S : Sender A f v legal Δ I s offset contact middle)
    (hN : 11 * A.scale.width < A.scale.restartLength)
    (hWhole : Boundaries A f origin e) (hStart : Boundaries A f origin s)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q) (hqEnd : q < e)
    {G available : ℤ} (hG : 0 < G) (hOffset : 0 ≤ offset)
    (hMargin : offset + G < A.scale.restartLength - 11 * A.scale.width)
    (hRoom : G ≤ q - ((data A f v s contact).base + offset))
    (hCenter : A.center s ≤ (data A f v s contact).base + offset)
    (hStd : ∀ j : ℕ, 0 < j →
      (data A f v s contact).base + (j : ℤ) * A.scale.restartLength + G ≤ q →
      StandardHead A f v ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength))
    {N : ℕ} (hLen : A.scale.restartLength = (N : ℤ))
    (hCov : ∀ (u : ℤ → α) t, legal u t ↔ legal (fun i => u (i + t)) 0)
    (hLegal : ∀ j : ℕ, legal v ((data A f v s contact).base + offset + (j : ℤ) * N))
    (P : Fields) (hShift : -A.scale.width ≤ P.normalizedShift)
    (next : ℤ → Prop)
    (hNext : ∀ j : ℕ, let b := (data A f v s contact).base + (j : ℤ) * A.scale.restartLength +
          A.scale.restartLength
      b ≤ q → q - b ≤ G → ¬ ShortAbsorb A f b → next b)
    (hMiddle : let base := (data A f v s contact).base
      q - base < A.scale.restartLength → ¬ TailTest A.scale P (q - base) →
      P.middle = true ∧ 65 * A.scale.restartLength ≤ 100 * (q - base) ∧
        q - base < A.scale.upper ((q - base) % A.scale.modulus) ∧
        ∃ b, A.scale.unmarkedEnd base q = some b) :
    ∃ j : ℕ, let base := (data A f v s contact).base
      let k := base + offset
      G ≤ q - (k + (j : ℤ) * A.scale.restartLength) ∧
      piece f k (k + (j : ℤ) * A.scale.restartLength) ∈
        (DeepPads.padding A.searches.d N legal)∗ ∧
      ∃ kind b, Stops A f P (base + (j : ℤ) * A.scale.restartLength) G available next
        (some q) kind b := by
  let base := (data A f v s contact).base
  let k := base + offset
  have hπ := B.width_pos A
  have hGmax : G ≤ A.scale.restartLength := by omega
  have hSkip (j : ℕ) (h : A.scale.restartLength ≤ q - (base + (j : ℤ) * A.scale.restartLength)) :
      SkippedAt A f (base + (j : ℤ) * A.scale.restartLength + A.scale.restartLength) := by
    have hEq : base + (j : ℤ) * A.scale.restartLength + A.scale.restartLength =
        base + ((j + 1 : ℕ) : ℤ) * A.scale.restartLength := by push_cast; ring
    have hReach := reaches_grid_before_mismatch B S hN hGmax hStart hq hStd (j + 1) (Nat.succ_pos _)
      (by change base + ((j + 1 : ℕ) : ℤ) * A.scale.restartLength ≤ q; omega)
    rw [hEq]
    exact hWhole.next_skipped B hN hReach (by omega)
  obtain ⟨j, hFit, hStop⟩ := stopping_coverage B P (by omega) hOffset hG hMargin hRoom hShift
    hSkip hNext hMiddle (e := available)
  refine ⟨j, hFit, ?_, hStop⟩
  change piece f k (k + (j : ℤ) * A.scale.restartLength) ∈ (DeepPads.padding _ _ _)∗
  rw [hLen]
  have hv : ShortPeriod A.searches.d v := (A.seed_spec.mp S.seed).1
  apply DeepPads.continuous_blocks_mem_star hCov hv (fun i _ => hLegal i)
  intro z hz hz'
  rw [hLen] at hFit
  exact agrees_before_first hq z (hCenter.trans hz) (by omega)

/-- Realize one previously selected index on the bounded receiver window. -/
theorem read_of_stop_and_unique {P : Positions ι} {C : Scales} {J : Finset ι}
    {early : Finset ℤ} {K G : ℤ} {normalizeShift : ι → ℤ} {next : ℤ → Prop}
    {cut avail stop : ℤ} {j : ℕ} {i : ι} {kind : Kind} {mode : Bool}
    (S : Sender A f v legal Δ I s (P.offset i) contact middle)
    (hScale : C.G = G) (hN : C.N = A.scale.restartLength)
    (hEll : C.ell ∣ C.N) (hPeriod : A.clock C.N = 0)
    (hCut : cut = (data A f v s contact).base + P.offset i + (j : ℤ) * C.N)
    (hPhase : legal v cut) (hVisible : cut + G ≤ avail)
    (hPure : AgreesOn f v cut (cut + G))
    (hq : MarkerSearch.FirstAfter {x | f x ≠ v x} cut q) (hQAvail : q < avail)
    (hUnique : Decodes C A.clock A.badClock P J early ((data A f v s contact).base + P.offset i)
      (observe A f v cut avail K) i)
    (hStop : Stops A f ⟨P.row i, P.middle i, normalizeShift i⟩
      ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength)
      G avail next (some q) kind stop) :
    Read A P C J early K normalizeShift legal next f v cut avail mode i kind stop := by
  have hDis : (observe A f v cut avail K).mismatch = some q := by
    change mismatch f v cut avail = some q
    rw [first_mismatch_from_disagreement hq, ite_eq_left hQAvail]
  have hBase : cut - P.offset i = (data A f v s contact).base +
      (j : ℤ) * A.scale.restartLength := by rw [hCut, hN]; ring
  refine ⟨hPhase, (A.seed_spec.mp S.seed).1, by rwa [hScale], by rwa [hScale], ?_, ?_, ?_⟩
  · have he := (decodes_insert_blocks C A.clock A.badClock P J early hEll hPeriod _ j
        (observe A f v cut avail K) i).mpr hUnique
    rwa [← hCut] at he
  · rwa [hBase, hScale, hDis]
  · intro he
    subst kind
    cases hStop


/-- The uninterrupted case realizes the entire physical padding language,
then leaves one full restart distance at the receiver. -/
theorem uninterrupted_coverage_with_padding (B : A.Bounds)
    (S : Sender A f v legal Δ I s offset contact middle)
    (hN : 11 * A.scale.width < A.scale.restartLength)
    (hWhole : Boundaries A f s e) (hStart : s < e)
    (hPure : AgreesOn f v (A.center s) e)
    {G : ℤ} (hG : 0 < G) (hOffset : 0 ≤ offset)
    (hMargin : offset + G < A.scale.restartLength)
    (hCenter : A.center s ≤ (data A f v s contact).base + offset)
    (hStd : ∀ j : ℕ, 0 < j →
      (data A f v s contact).base + (j : ℤ) * A.scale.restartLength + A.scale.stop ≤ e →
      StandardHead A f v ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength))
    {N : ℕ} (hLen : A.scale.restartLength = (N : ℤ))
    (hCov : ∀ (u : ℤ → α) t, legal u t ↔ legal (fun i => u (i + t)) 0)
    (hLegal : ∀ j : ℕ, legal v ((data A f v s contact).base + offset + (j : ℤ) * N))
    (P : Fields) (next : ℤ → Prop) :
    ∃ j : ℕ, let base := (data A f v s contact).base
      let k := base + offset
      k + (j : ℤ) * A.scale.restartLength + G ≤ e ∧
      piece f k (k + (j : ℤ) * A.scale.restartLength) ∈
        (DeepPads.padding A.searches.d N legal)∗ ∧
      Stops A f P (base + (j : ℤ) * A.scale.restartLength) G e next none .noDisagreement e := by
  let base := (data A f v s contact).base
  let cut := base + offset
  obtain ⟨j, hFit, hStop⟩ := word_end_stopping_coverage B S hN hWhole hStart hPure hStd P next hG
    hOffset hMargin
  change G ≤ e - (base + (j : ℤ) * A.scale.restartLength + offset) at hFit
  refine ⟨j, by omega, ?_, hStop⟩
  change piece f cut (cut + (j : ℤ) * A.scale.restartLength) ∈ (DeepPads.padding _ _ _)∗
  rw [hLen]
  apply DeepPads.continuous_blocks_mem_star hCov (A.seed_spec.mp S.seed).1 (fun i _ => hLegal i)
  intro x hx hx'
  rw [hLen] at hFit
  exact hPure x (hCenter.trans hx) (by omega)

theorem read_at_wordEnd_and_unique {P : Positions ι} {C : Scales} {J : Finset ι}
    {early : Finset ℤ} {K G : ℤ} {normalizeShift : ι → ℤ} {next : ℤ → Prop}
    {cut : ℤ} {j : ℕ} {i : ι}
    (S : Sender A f v legal Δ I s (P.offset i) contact middle)
    (hScale : C.G = G) (hN : C.N = A.scale.restartLength)
    (hEll : C.ell ∣ C.N) (hPeriod : A.clock C.N = 0)
    (hCut : cut = (data A f v s contact).base + P.offset i + (j : ℤ) * C.N)
    (hPhase : legal v cut) (hVisible : cut + G ≤ e) (hPure : AgreesOn f v cut e)
    (hUnique : Decodes C A.clock A.badClock P J early ((data A f v s contact).base + P.offset i)
      (observe A f v cut e K) i)
    (hStop : Stops A f ⟨P.row i, P.middle i, normalizeShift i⟩
      ((data A f v s contact).base + (j : ℤ) * A.scale.restartLength)
      G e next none .noDisagreement e) :
    Read A P C J early K normalizeShift legal next f v cut e true i .noDisagreement e := by
  have hDis : (observe A f v cut e K).mismatch = none := mismatch_none_of_agrees hPure
  have hBase : cut - P.offset i = (data A f v s contact).base +
      (j : ℤ) * A.scale.restartLength := by rw [hCut, hN]; ring
  refine ⟨hPhase, (A.seed_spec.mp S.seed).1, by rwa [hScale], ?_, ?_, ?_, fun _ => rfl⟩
  · rw [hScale]
    exact fun x hx hx' => hPure x hx (hx'.trans_le hVisible)
  · have he := (decodes_insert_blocks C A.clock A.badClock P J early hEll hPeriod _ j
        (observe A f v cut e K) i).mpr hUnique
    rwa [← hCut] at he
  · rwa [hBase, hScale, hDis]

end StarHeight.DeepPhysical
