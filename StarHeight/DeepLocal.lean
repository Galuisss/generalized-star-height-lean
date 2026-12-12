module

public import StarHeight.DeepEvalLocal
public import StarHeight.DeepReceiver

@[expose] public section

namespace StarHeight.DeepLocal

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint
open DeepHead DeepFilter DeepStop DeepReceiver

variable {α V ι : Type*} [AddCommGroup V]
variable {A : Parameters α V}

structure HeadWindow (A : Parameters α V) (f f' : ℤ → α) (s l b : ℤ) : Prop where
  visible : A.HeadVisible s l b
  head : A.headFault f s ↔ A.headFault f' s
  contact : A.contactBase f s = A.contactBase f' s

theorem HeadWindow.evaluate {f f' : ℤ → α} {s l b : ℤ}
    (H : HeadWindow A f f' s l b) (B : A.Bounds) (hAdj : (A.adjustLength : ℤ) ≤ 2 * A.scale.width)
    (he : AgreesOn f f' l b) (hend : (A.evaluate f s).ending ≤ b) :
    A.evaluate f s = A.evaluate f' s :=
  DeepEvalLocal.evaluate_congr_at_end B H.visible hAdj he hend H.head H.contact

structure SendWindow (A : Parameters α V) (f f' : ℤ → α) (s b I : ℤ) (contact : Option ℤ) : Prop where
  head : HeadWindow A f f' s s b
  contact_visible : ∀ h, contact = some h → A.HeadVisible h s b
  prediction_nonneg : 0 ≤ I

private theorem auxiliary_agrees_of_visible {f f' : ℤ → α} {h s b m : ℤ}
    (H : A.HeadVisible h s b) (he : AgreesOn f f' s b) (hm : A.η f h = some m) :
    A.adjustmentSeed f (m + A.auxiliary) = A.adjustmentSeed f' (m + A.auxiliary) := by
  have hel := ((EndSearch.search_some A.searches.B_pos A.searches.S_nonneg).mp hm).1
  obtain ⟨hLo, hHi⟩ := abs_le.mp (hel.2.trans (EndSearch.width_bounds
    A.searches.B_pos A.searches.S_nonneg).2)
  have hL := H.aux_left
  have hR := H.aux_right
  exact A.adjustmentSeed_congr (fun x hx hx' => he x (by omega) (by omega))

theorem sender_congr {f f' v : ℤ → α} {s b I P : ℤ} {contact : Option ℤ} {Δ : Set ℤ}
    {legal : (ℤ → α) → ℤ → Prop} {middle : Bool}
    (he : AgreesOn f f' s b) (W : SendWindow A f f' s b I contact)
    (hb : (data A f v s contact).base + P = b)
    (H : Sender A f v legal Δ I s P contact middle) :
    data A f v s contact = data A f' v s contact ∧
      Sender A f' v legal Δ I s P contact middle := by
  have hs := W.head.visible.search
  have hη : A.η f s = A.η f' s := (A.searches.searches_congr hs he).1
  have hηc (h : ℤ) (hh : contact = some h) : A.η f h = A.η f' h :=
    (A.searches.searches_congr (W.contact_visible h hh).search he).1
  have hAux (h m : ℤ) (hh : contact = some h) (hm : A.η f h = some m) :
      A.adjustmentSeed f (m + A.auxiliary) = A.adjustmentSeed f' (m + A.auxiliary) :=
    auxiliary_agrees_of_visible (W.contact_visible h hh) he hm
  have hD : data A f v s contact = data A f' v s contact := by
    cases hh : contact with
    | none => rfl
    | some h =>
      have hηc' := hηc h hh
      cases hm : A.η f h with
      | none => rw [data_unmarked A hm, data_unmarked A (hηc'.symm.trans hm)]
      | some m =>
        have hv := H.auxiliary_agrees h m hh hm
        have hv' := (hAux h m hh hm).symm.trans hv
        rw [data_marked A hm, data_marked A (hηc'.symm.trans hm),
          marked_base_eq_of_auxiliary A hv, marked_base_eq_of_auxiliary A hv']
  have hContact : DeepHead.contactBase A f v s contact = DeepHead.contactBase A f' v s contact := by
    cases contact with
    | none => rfl
    | some h => exact congrArg (fun r => some r.base) hD
  have hc := hs.2.2.1
  refine ⟨hD, hη.symm.trans H.no_marker, fun hh => H.good_head (W.head.head.mpr hh), ?_, ?_,
    H.displacement, ?_, ?_, ?_, ?_⟩
  · exact (A.seed_congr (fun x hx hx' => he x (hc.trans hx) (hx'.trans_le hs.2.2.2))).symm.trans H.seed
  · exact W.head.contact.symm.trans (H.contact_base.trans hContact)
  · intro h m hh hη'
    have hm := (hηc h hh).trans hη'
    exact (hAux h m hh hm).symm.trans (H.auxiliary_agrees h m hh hm)
  · rw [← hD, hb]
    intro x hx hx'
    exact (he x (hc.trans hx) hx').symm.trans (H.continuation x hx (by simpa only [hb] using hx'))
  · rw [← hD]
    exact H.legal_cut
  · intro hm
    obtain ⟨hNone, hNear, hp⟩ := H.middle_tests hm
    refine ⟨hNone, hNear, ?_⟩
    rw [← hD, hb]
    intro x hx hx'
    exact (he x (by have := W.prediction_nonneg; omega) hx').symm.trans
      (hp x hx (by simpa only [hb] using hx'))

theorem observe_congr {f f' v : ℤ → α} {k e K : ℤ} (he : AgreesOn f f' k e) :
    observe A f v k e K = observe A f' v k e K := by
  have hq : mismatch f v k e = mismatch f' v k e := mismatch_congr he
  simp only [observe, ← hq]
  cases hb : mismatch f v k e with
  | none =>
    have hPos : 0 < A.adjustLength :=
      (pow_pos (by have := A.searches.d_ge; omega : 0 < A.searches.d) 2).trans_le A.adjustMin
    have h : ¬ e + A.adjustLength ≤ e := by omega
    simp only [Option.getD_none, ite_eq_right h]
  | some q =>
    simp only [Option.getD_some]
    by_cases h : q + A.adjustLength ≤ e
    · have hq₀ := (mismatch_found hb).1.2.1
      have hs := A.adjustmentSeed_congr (z := q) (fun x hx hx' => he x (hq₀.trans hx) (hx'.trans_le h))
      simp only [ite_eq_left h, adjustedAnchor, hs]
    · simp only [ite_eq_right h]

theorem stops_congr (B : A.Bounds) {f f' : ℤ → α} {P : Fields} {base G k e stop : ℤ}
    {next : ℤ → Prop} {q : Option ℤ} {kind : Kind}
    (hAdj : (A.adjustLength : ℤ) ≤ 2 * A.scale.width) (he : AgreesOn f f' k e) (hbe : stop ≤ e)
    (W : kind = .absorb → HeadWindow A f f' (base + A.scale.restartLength) k e)
    (S : Stops A f P base G e next q kind stop) :
    Stops A f' P base G e next q kind stop := by
  cases S with
  | endOfWord h => exact .endOfWord h
  | tail h t => exact .tail h t
  | middle f h g b => exact .middle f h g b
  | nextSender lo hi short sender => exact .nextSender lo hi short sender
  | absorb lo hi hInside hSkipped hShort =>
    have hw := W rfl
    have hf := hw.evaluate B hAdj he hbe
    have hx : A.exceptional f (base + A.scale.restartLength) ↔
        A.exceptional f' (base + A.scale.restartLength) := by
      unfold Parameters.exceptional
      rw [hf, hw.head]
    rw [hf]
    exact .absorb lo hi (hf ▸ hInside) (by simpa only [SkippedAt, ← hf, ← hx] using hSkipped)
      (fun h => by simpa only [ShortAbsorb, ← hx, ← hw.head, ← hf] using hShort h)

theorem read_congr (B : A.Bounds) {P : Positions ι} {C : Scales} {J : Finset ι}
    {early : Finset ℤ} {K : ℤ} {shift : ι → ℤ} {legal : (ℤ → α) → ℤ → Prop}
    {next : ℤ → Prop} {f f' v : ℤ → α} {k e : ℤ} {mode : Bool} {i : ι} {kind : Kind} {b : ℤ}
    (hAdj : (A.adjustLength : ℤ) ≤ 2 * A.scale.width) (he : AgreesOn f f' k e) (hbe : b ≤ e)
    (W : kind = .absorb → HeadWindow A f f' (k - P.offset i + A.scale.restartLength) k e)
    (H : Read A P C J early K shift legal next f v k e mode i kind b) :
    Read A P C J early K shift legal next f' v k e mode i kind b := by
  have ho := observe_congr (A := A) (K := K) (v := v) he
  refine ⟨H.legal_phase, H.period, H.visible, ?_, ho ▸ H.index, ?_, H.actual_end⟩
  · intro x hx hx'
    exact (he x hx (hx'.trans_le H.visible)).symm.trans (H.continuation x hx hx')
  · rw [← ho]
    exact stops_congr B hAdj he hbe W H.stopped

end StarHeight.DeepLocal
