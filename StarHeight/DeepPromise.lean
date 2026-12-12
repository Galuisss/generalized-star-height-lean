module

public import StarHeight.DeepCoverRead
public import StarHeight.DeepObservation

@[expose] public section

namespace StarHeight.DeepPhysical

open OAI.GeneralizedStarHeight WordIntervals
open EpisodeTerminal DeepStop DeepLanguage
open scoped Computability

variable {α V ι R U : Type*} [AddCommGroup V]
variable {A : Parameters α V} {E : Tests α V ι R U}
variable {f : ℤ → α} {b e q : ℤ}

/-- A short promise is taken from an actual possible send. The bounds on
its length ensure room for the complete adjustment when needed. -/
theorem take_promise {w : List α} {state : R} (hbe : b ≤ e)
    (hw : w ∈ E.send (state, [])) (hPrefix : w <+: piece f b e)
    (hSize : E.promiseMin ≤ w.length) (hPositive : 0 < E.promiseMin) :
    ∃ p : List α, p.length = E.promiseMin ∧ p ≠ [] ∧ Realizes p b f ∧ p <+: piece f b e ∧
      ∃ w' ∈ E.send (state, []), p <+: w' := by
  let p := w.take E.promiseMin
  have hp : p <+: w := List.take_prefix ..
  have hLen : p.length = E.promiseMin := by simp only [p, List.length_take, min_eq_left hSize]
  have hP := hp.trans hPrefix
  refine ⟨p,hLen,?_,(DeepLanguage.Tests.realizes_interval f hbe).prefix hP,hP,w,hw,hp⟩
  intro he
  rw [he,List.length_nil] at hLen
  omega

theorem adjustment_with_promise {p : List α} {G available : ℤ}
    (hSize : G + (A.adjustLength : ℤ) ≤ p.length)
    (hShort : q - b ≤ G) (hAvail : available = b + p.length) :
    q + A.adjustLength ≤ available := by omega

/-- Only the uninterrupted stop reads the physical word end. Once a
disagreement is present, replacing the available suffix window preserves
the endpoint test, with evidence for the next sender mapped separately. -/
theorem restrict_disagreement_stop {P : Fields} {base G available available' : ℤ}
    {next next' : ℤ → Prop} {kind : Kind}
    (H : Stops A f P base G available next (some q) kind b)
    (hNext : kind = .nextSender → next (base + A.scale.restartLength) →
      next' (base + A.scale.restartLength)) :
    Stops A f P base G available' next' (some q) kind b := by
  cases H with
  | tail hr hf => exact .tail hr hf
  | middle hf hr hb h => exact .middle hf hr hb h
  | absorb lo hi inside sk sh => exact .absorb lo hi inside sk sh
  | nextSender lo hi sh h => exact .nextSender lo hi sh (hNext rfl h)

theorem restrict_stop_to_concrete_promise {P : Fields} {base G available : ℤ}
    {next : ℤ → Prop} {kind : Kind} {p : List α}
    (H : Stops A f P base G available next (some q) kind b)
    (hKind : kind = .nextSender ↔ p ≠ []) :
    Stops A f P base G (b + p.length) (fun z => z = b ∧ p ≠ []) (some q) kind b := by
  apply restrict_disagreement_stop H
  intro hTrue _
  subst kind
  cases H
  exact ⟨rfl,hKind.mp rfl⟩

end StarHeight.DeepPhysical

namespace StarHeight.EarlyPlan.Program

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers EarlyState
open EpisodeTerminal DeepStop DeepLanguage DeepFilter DeepHead
open scoped Computability

variable {α W M X ι : Type*} [AddCommGroup W] [Monoid M] [Fintype M]
variable {g K r d N h : ℕ} (P : Program α W M g K r d N)
variable (E : Tests α W ι (Space M × Memory M g K r) (Space M))
variable (B : Mail α W M X g K r d N h P) (tag : ι → Message M X g K r h)

/-- Convert a selected disagreement stop into a real covered transmission.
The receiver need only see its own bounded word and the promised prefix. -/
theorem deepCover_disagreement {f v : ℤ → α} {s k l b q available : ℤ}
    {j : EarlyPlan.Join α M g K r} {p : List α} {i : ι} {kind : Kind} {mode : Bool}
    (hPayload : E.payload = P.payload B tag (fun v i => (E.positions v).offset i))
    (hBounds : E.terminal.Bounds)
    (hLong : 11*E.terminal.scale.width < E.terminal.scale.restartLength)
    (hScale : E.scales.N = E.terminal.scale.restartLength)
    (hEll : E.scales.ell ∣ E.scales.N) (hPeriod : E.terminal.clock E.scales.N = 0)
    (hOffset : 0 ≤ (E.positions v).offset i)
    (hOffsetMax : (E.positions v).offset i < E.terminal.scale.restartLength)
    (hLimit : 2*E.terminal.scale.restartLength + 4*E.terminal.scale.width ≤ E.limit)
    (n : ℕ) (hsk : s < k) (hkl : k ≤ l)
    (hCut : l = k + (n : ℤ)*E.scales.N)
    (hSend : E.SendAt f v s k j.1 i) (hPadding : E.Padding f k l)
    (hKind : kind = .nextSender ↔ p ≠ [])
    (hPhase : E.legal v l) (hG : 0 ≤ E.scales.G)
    (hRoom : l + E.scales.G ≤ q) (hq : MarkerSearch.FirstAfter {x | f x ≠ v x} l q)
    (hQAvail : q < b + p.length)
    (hAdjustment : 0 ≤ E.terminal.adjustedAnchor f v q - q ∧
      E.terminal.adjustedAnchor f v q - q ≤ E.adjustmentBounds)
    (hWide : Decodes E.scales E.terminal.clock E.terminal.badClock (E.positions v) (E.indices v)
      E.early k (wideObservation q E.adjustmentBounds) i)
    (hTrue : Retains E.scales E.terminal.clock E.terminal.badClock (E.positions v) k
      (observe E.terminal f v l (b + p.length) E.adjustmentBounds) i)
    {next : ℤ → Prop}
    (hStop : Stops E.terminal f ⟨(E.positions v).row i,
      (E.positions v).middle i, E.normalizeShift v i⟩
      ((data E.terminal f v s (E.contact f s)).base + (n : ℤ)*E.terminal.scale.restartLength)
      E.scales.G available next (some q) kind b)
    (hIncoming : j.2 <+: piece f s k) (hOutgoing : Realizes p b f)
    (hNext : p ≠ [] → p.length = E.promiseMin ∧
      ∃ w ∈ E.send ((P.deepResult E B tag i f v l b kind p).1, []), p <+: w) :
    Nonempty (DeepCover E f s b j (P.deepResult E B tag i f v l b kind p) mode) := by
  let base := (data E.terminal f v s (E.contact f s)).base
  have hk : k = base + (E.positions v).offset i := hSend.2.1
  have hL : l = base + (n : ℤ)*E.terminal.scale.restartLength + (E.positions v).offset i := by
    rw [hScale] at hCut
    omega
  have hBound := DeepBounds.stop_distance_bound hBounds _ hLong hOffset hStop
  have hPos := DeepBounds.stop_is_ahead hBounds _ hOffsetMax
    (fun z hz => by have hw := Option.some.inj hz.symm; subst z; omega) hStop
  have hlb : l ≤ b := by change base + _ + _ < b at hPos; omega
  have hSize : (piece f l b).length ≤ E.limit := by
    have hLen := length_piece (f := f) hlb
    change b - (base + (n : ℤ)*E.terminal.scale.restartLength + (E.positions v).offset i) ≤ _ at hBound
    omega
  have hPos' : (observe E.terminal f v l (b + p.length) E.adjustmentBounds).position = q := by
    simp only [Observation.position, observe, DeepCross.first_mismatch_from_disagreement hq,
      ite_eq_left hQAvail, Option.getD_some]
  have hUnique := decoded_observe_of_wide hPos' hAdjustment hTrue hWide
  rw [hk] at hUnique
  have hStop' := DeepPhysical.restrict_stop_to_concrete_promise hStop hKind
  have hRead := DeepPhysical.read_of_stop_and_unique (mode := mode) hSend.2.2.2.1 rfl hScale hEll hPeriod
    (hk ▸ hCut) hPhase (by omega)
    (fun z hz hz' => DeepCross.agrees_before_first hq z hz (hz'.trans_le hRoom))
    hq hQAvail hUnique hStop'
  exact P.deepCover_of_read E B tag hPayload hsk hkl hlb hSend hPadding hKind hRead
    hIncoming hOutgoing hSize hNext


/-- At an uninterrupted word end, the chosen index and padding expose
exactly one remaining restart distance. -/
theorem deepCover_uninterrupted {f v : ℤ → α} {s k l e : ℤ}
    {j : EarlyPlan.Join α M g K r} {i : ι}
    (hPayload : E.payload = P.payload B tag (fun v i => (E.positions v).offset i))
    (hScale : E.scales.N = E.terminal.scale.restartLength)
    (hEll : E.scales.ell ∣ E.scales.N) (hPeriod : E.terminal.clock E.scales.N = 0)
    (hG : 0 ≤ E.scales.G) (hLimit : E.terminal.scale.restartLength ≤ E.limit)
    (hOffset : 0 ≤ (E.positions v).offset i) (n : ℕ)
    (hsk : s < k) (hkl : k ≤ l) (hCut : l = k + (n : ℤ)*E.scales.N)
    (hSend : E.SendAt f v s k j.1 i) (hPadding : E.Padding f k l)
    (hPhase : E.legal v l) (hPure : AgreesOn f v l e) (hVisible : l + E.scales.G ≤ e)
    (hWide : Decodes E.scales E.terminal.clock E.terminal.badClock (E.positions v) (E.indices v)
      E.early k (wideObservation e E.adjustmentBounds) i)
    (hEnd : e - ((data E.terminal f v s (E.contact f s)).base + (n : ℤ)*E.terminal.scale.restartLength) =
      E.terminal.scale.restartLength)
    (hIncoming : j.2 <+: piece f s k) :
    Nonempty (DeepCover E f s e j (P.deepResult E B tag i f v l e .noDisagreement []) true) := by
  let base := (data E.terminal f v s (E.contact f s)).base
  have hk : k = base + (E.positions v).offset i := hSend.2.1
  have hL : l = base + (n : ℤ)*E.terminal.scale.restartLength + (E.positions v).offset i := by
    rw [hScale] at hCut
    omega
  have hle : l ≤ e := by omega
  have hSize : (piece f l e).length ≤ E.limit := by
    have hLen := length_piece (f := f) hle
    change e - (base + (n : ℤ)*E.terminal.scale.restartLength) = _ at hEnd
    omega
  have hR : Decodes E.scales E.terminal.clock E.terminal.badClock (E.positions v) (E.indices v)
      E.early (base + (E.positions v).offset i) (observe E.terminal f v l e E.adjustmentBounds) i := by
    rw [observe_uninterrupted (mismatch_none_of_agrees hPure),← hk]
    exact hWide
  have hRead := DeepPhysical.read_at_wordEnd_and_unique
    (normalizeShift := E.normalizeShift v) (next := fun z => z=e ∧ ([] : List α) ≠ []) hSend.2.2.2.1 rfl hScale hEll hPeriod
    (hk ▸ hCut) hPhase hVisible hPure hR (.endOfWord hEnd)
  have hEndRead : DeepReceiver.Read E.terminal (E.positions v) E.scales (E.indices v) E.early E.adjustmentBounds
      (E.normalizeShift v) E.legal (fun z => z = e ∧ ([] : List α) ≠ [])
      f v l (e+([] : List α).length) true i .noDisagreement e := by
    simpa only [List.length_nil,Nat.cast_zero,add_zero] using hRead
  exact P.deepCover_of_read E B tag hPayload hsk hkl hle hSend hPadding
    (by simp) hEndRead hIncoming (by intro i; exact Fin.elim0 i) hSize (by simp)


theorem not_canFinish_of_short_refusal {f : ℤ → α} {s : ℤ}
    (hs : SkippedAt P.E f s) (hShort : ¬ ShortAbsorb P.E f s) :
    ¬ P.CanFinish f s := by
  rintro ⟨hEarly,_⟩
  rcases hs with hRestart | hExceptional
  · rcases hEarly with hHead | hSecondary
    · exact hShort (.inr ⟨hRestart,hHead⟩)
    · exact hShort (.inl hSecondary.1.1)
  · exact hShort (.inl hExceptional)

/-- The coverage branch may require the next origin to need a deep
sender. This condition is separate from verifying a proposed sender. -/
theorem canPlan_of_cover_stop {f : ℤ → α} {s : ℤ}
    {right : EarlyPlan.Join α M g K r} {kind : Kind}
    (hNext : kind = .nextSender → SkippedAt P.E f s ∧ ¬ ShortAbsorb P.E f s)
    (hOthers : kind ≠ .nextSender → P.run.record f s = none ∧ right.2 = []) :
    P.canPlan f s right := by
  by_cases h : kind = .nextSender
  · exact fun _ => P.not_canFinish_of_short_refusal (hNext h).1 (hNext h).2
  · obtain ⟨hr,hp⟩ := hOthers h
    rintro (hMem | hProm)
    · exact (hMem hr).elim
    · exact (hProm hp).elim


/-- The readiness condition carried between transmissions records a bounded
prefix of the actual unread word. -/
def promised (E : Tests α W ι (Space M × Memory M g K r) (Space M))
    (f : ℤ → α) (e s : ℤ) (p : List α) : Prop :=
  p = [] ∨ p.length = E.promiseMin ∧ p <+: piece f s e

omit [Monoid M] [Fintype M] in
theorem promised_of_prefix {f : ℤ → α} {e s : ℤ} {p : List α}
    (h : p <+: piece f s e) (hSize : p ≠ [] → p.length = E.promiseMin) :
    promised E f e s p := by
  by_cases hnil : p = []
  · exact .inl hnil
  · exact .inr ⟨hSize hnil,h⟩

omit [Monoid M] [Fintype M] in
theorem promised_prefix_of_long_send {f : ℤ → α} {e s k : ℤ} {p : List α}
    (hsk : s ≤ k) (hke : k ≤ e) (hSend : E.promiseMin ≤ (piece f s k).length)
    (hp : promised E f e s p) : p <+: piece f s k := by
  rcases hp with rfl | ⟨hSize,hp⟩
  · exact List.nil_prefix
  · have hWord : piece f s k <+: piece f s e :=
      ⟨piece f k e, (piece_append f hsk hke).symm⟩
    exact List.prefix_of_prefix_length_le hp hWord (by omega)

end StarHeight.EarlyPlan.Program
