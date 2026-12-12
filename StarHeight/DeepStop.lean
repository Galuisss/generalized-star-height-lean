module

public import StarHeight.DeepRounding

@[expose] public section

namespace StarHeight.DeepStop

open EpisodeTerminal.Parameters
open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeTerminal EpisodeEndpoint

variable {α V : Type*} [AddCommGroup V]

/-- The endpoint-relevant part of the decoded deep message. -/
structure Fields where
  row : DeepHead.Row
  middle : Bool
  normalizedShift : ℤ
  deriving DecidableEq

def TailTest (E : Scale) (P : Fields) (r : ℤ) : Prop :=
  match P.row with
  | .marked => E.restartLength - 19 * E.width ≤ r
  | .plain | .unmarked =>
    E.upper ((r + P.normalizedShift) % E.modulus) ≤ r + P.normalizedShift

noncomputable def tailEnd (E : Scale) (base q : ℤ) : ℤ :=
  open Classical in
  if q - base < E.stop then q + 15 * E.width else base + E.restartLength

def SkippedAt (A : Parameters α V) (f : ℤ → α) (s : ℤ) : Prop :=
  (A.evaluate f s).regular = false ∨ A.exceptional f s

def ShortAbsorb (A : Parameters α V) (f : ℤ → α) (s : ℤ) : Prop :=
  A.exceptional f s ∨ ((A.evaluate f s).regular = false ∧ A.headFault f s)

inductive Kind where
  | noDisagreement
  | tail
  | middle
  | absorb
  | nextSender
  deriving DecidableEq

/-- The stopping tests use the reconstructed base and the first disagreement,
with the physical end used only in the uninterrupted case. -/
inductive Stops (A : Parameters α V) (f : ℤ → α) (P : Fields) (base G e : ℤ)
    (nextSender : ℤ → Prop) : Option ℤ → Kind → ℤ → Prop where
  | endOfWord (h : e - base = A.scale.restartLength) :
      Stops A f P base G e nextSender none .noDisagreement e
  | tail {q : ℤ} (range : q - base < A.scale.restartLength)
      (test : TailTest A.scale P (q - base)) :
      Stops A f P base G e nextSender (some q) .tail (tailEnd A.scale base q)
  | middle {q b : ℤ} (flag : P.middle = true)
      (range : 65 * A.scale.restartLength ≤ 100 * (q - base))
      (before : q - base < A.scale.upper ((q - base) % A.scale.modulus))
      (stop : A.scale.unmarkedEnd base q = some b) :
      Stops A f P base G e nextSender (some q) .middle b
  | absorb {q : ℤ}
      (lo : A.scale.restartLength ≤ q - base)
      (hi : q - base < 2 * A.scale.restartLength + 4 * A.scale.width)
      (inside : q < (A.evaluate f (base + A.scale.restartLength)).ending)
      (skipped : SkippedAt A f (base + A.scale.restartLength))
      (short : q - (base + A.scale.restartLength) ≤ G → ShortAbsorb A f (base + A.scale.restartLength)) :
      Stops A f P base G e nextSender (some q) .absorb
        (A.evaluate f (base + A.scale.restartLength)).ending
  | nextSender {q : ℤ}
      (lo : A.scale.restartLength ≤ q - base)
      (hi : q - base < 2 * A.scale.restartLength + 4 * A.scale.width)
      (short : q - (base + A.scale.restartLength) ≤ G)
      (sender : nextSender (base + A.scale.restartLength)) :
      Stops A f P base G e nextSender (some q) .nextSender (base + A.scale.restartLength)

variable {A : Parameters α V} {f v : ℤ → α} {s q base : ℤ}

theorem mismatch_none_of_agrees {f v : ℤ → α} {l b : ℤ}
    (h : AgreesOn f v l b) : mismatch f v l b = none := by
  apply MarkerSearch.search_none.mpr
  intro i hi hil hir
  exact hi (h i hil (by omega))

theorem tailEnd_eq_restartEnd_first (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q) :
    A.scale.restartEnd base (A.nextMismatch f v (A.center s) base) = tailEnd A.scale base q := by
  unfold Parameters.nextMismatch
  rw [DeepCross.first_mismatch_from_disagreement hq]
  by_cases h : q < base + A.scale.stop
  · have h' : q - base < A.scale.stop := by omega
    simp [h, h', Scale.restartEnd, tailEnd]
  · have h' : ¬ q - base < A.scale.stop := by omega
    simp [h, h', Scale.restartEnd, tailEnd]

theorem same_restart_base (H : DeepHead.Sender A f v legal Δ I s P contact middle) :
    (A.restart f s v (A.normalize v s)).base = (DeepHead.data A f v s contact).base :=
  DeepHead.data_base_eq_terminal A f v s contact H.good_head H.contact_base

/-- For the initial no-contact or unmarked-contact restart, the true
classification uses the distance from the original normalized origin. -/
theorem initial_restart_tail (H : DeepHead.Sender A f v legal Δ I s P contact middle)
    (hWidth : 0 < A.scale.width)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q)
    (hTest : A.scale.upper ((q - A.normalize v s) % A.scale.modulus) ≤ q - A.normalize v s) :
    (A.evaluate f s).regular = false ∧
      (A.evaluate f s).ending = tailEnd A.scale (DeepHead.data A f v s contact).base q := by
  have he : A.evaluate f s = A.unmarked f s v := by simp [Parameters.evaluate, H.no_marker, H.seed]
  have hUn : A.unmarked f s v = A.restart f s v (A.normalize v s) := by
    have hNext : A.nextMismatch f v (A.center s) (A.normalize v s) =
        (if q < A.normalize v s + A.scale.stop then some q else none) :=
      DeepCross.first_mismatch_from_disagreement hq
    by_cases hq' : q < A.normalize v s + A.scale.stop
    · have hlo : ¬ q - A.normalize v s < A.scale.lower ((q - A.normalize v s) % A.scale.modulus) := by
        unfold Scale.upper at hTest
        unfold Scale.lower
        omega
      simp [Parameters.unmarked, hNext, hq', Scale.unmarkedEnd, hlo, not_lt_of_ge hTest]
    · simp [Parameters.unmarked, hNext, hq']

  rw [he, hUn]
  have hb := same_restart_base H
  have hend : (A.restart f s v (A.normalize v s)).ending =
      A.scale.restartEnd (A.restart f s v (A.normalize v s)).base
        (A.nextMismatch f v (A.center s) (A.restart f s v (A.normalize v s)).base) := rfl
  rw [hend, hb, tailEnd_eq_restartEnd_first hq]
  exact ⟨rfl, rfl⟩

/-- A standard start on the continuing template is a restart unless the
search reaches a discrepancy before its restart threshold. -/
structure StandardHead (A : Parameters α V) (f v : ℤ → α) (s : ℤ) : Prop where
  no_marker : A.η f s = none
  no_anchor : A.ζ f s = none
  seed : A.seed f (A.center s) = some v
  normalized : A.normalize v s = s
  good : ¬ A.headFault f s
  no_contact : A.contactBase f s = none

theorem StandardHead.full_restart (H : StandardHead A f v s)
    (hPure : AgreesOn f v (A.center s) (s + A.scale.stop)) :
    (A.evaluate f s).regular = false ∧ (A.evaluate f s).base = s ∧
      (A.evaluate f s).ending = s + A.scale.restartLength := by
  have hNone : A.nextMismatch f v (A.center s) s = none :=
    mismatch_none_of_agrees hPure
  simp [Parameters.evaluate, H.no_marker, H.seed, Parameters.unmarked, H.normalized, hNone,
    Parameters.restart, H.good, H.no_contact, Scale.restartEnd]

theorem StandardHead.tail (H : StandardHead A f v s)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q)
    (hLower : A.scale.lower ((q - s) % A.scale.modulus) ≤ q - s) :
    (A.evaluate f s).ending = tailEnd A.scale s q := by
  have hRestart : (A.restart f s v s).ending = tailEnd A.scale s q := by
    simpa only [Parameters.restart, ite_eq_right H.good, H.no_contact, Option.getD_none] using
      tailEnd_eq_restartEnd_first (base := s) hq
  have hInit : A.evaluate f s = A.unmarked f s v := by simp [Parameters.evaluate, H.no_marker, H.seed]
  have hNext : A.nextMismatch f v (A.center s) s =
      (if q < s + A.scale.stop then some q else none) :=
    DeepCross.first_mismatch_from_disagreement hq
  by_cases h : q < s + A.scale.stop
  · have h₀ : ¬ q - s < A.scale.lower ((q - s) % A.scale.modulus) := not_lt_of_ge hLower
    by_cases h₁ : q - s < A.scale.upper ((q - s) % A.scale.modulus)
    · have hstop : q - s < A.scale.stop := by omega
      simp [hInit, Parameters.unmarked, H.normalized, hNext, h, Scale.unmarkedEnd, h₀, h₁, tailEnd, hstop]
    · simp [hInit, Parameters.unmarked, H.normalized, hNext, h, Scale.unmarkedEnd, h₀, h₁, hRestart]
  · simp [hInit, Parameters.unmarked, H.normalized, hNext, h, hRestart]

theorem initial_middle_end (H : DeepHead.Sender A f v legal Δ I s P contact middle)
    (hMiddle : middle = true)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (A.center s) q)
    (hBefore : q < (DeepHead.data A f v s contact).base + A.scale.stop)
    (hEnd : A.scale.unmarkedEnd (DeepHead.data A f v s contact).base q = some b) :
    (A.evaluate f s).ending = b := by
  have hContact := (H.middle_tests hMiddle).1
  subst contact
  have hInit : A.evaluate f s = A.unmarked f s v := by simp [Parameters.evaluate, H.no_marker, H.seed]
  have hNext : A.nextMismatch f v (A.center s) (A.normalize v s) = some q := by
    unfold Parameters.nextMismatch
    rw [DeepCross.first_mismatch_from_disagreement hq]
    exact ite_eq_left hBefore
  simp only [DeepHead.data_plain] at hEnd
  simp [hInit, Parameters.unmarked, hNext, hEnd]

/-- Optimizing the number of padding blocks leaves the disagreement
strictly before the end of the second potential episode. -/
theorem maximal_padding_range {N G P q v : ℤ} (hN : 0 < N)
    (hP : 0 ≤ P) (hG : 0 < G) (hSum : P + G < N)
    (hFit : G ≤ q - (v + P)) :
    ∃ j : ℕ, G ≤ q - (v + P + (j : ℤ) * N) ∧
      0 < q - (v + (j : ℤ) * N) ∧ q - (v + (j : ℤ) * N) < 2 * N ∧
      ∀ i : ℕ, G ≤ q - (v + P + (i : ℤ) * N) → i ≤ j := by
  obtain ⟨j, h₁, h₂, h₃⟩ := EpisodeDeep.maximal_block_count hN hFit
  exact ⟨j, h₁, by omega, by omega, h₃⟩

/-- At the actual uninterrupted word end the maximal padding count
leaves exactly one restart length. -/
theorem maximal_padding_wordEnd {N G P q v : ℤ} (hN : 0 < N)
    (hP : 0 ≤ P) (hG : 0 < G) (hSum : P + G < N)
    (hFit : G ≤ q - (v + P)) (hGrid : N ∣ q - v) :
    ∃ j : ℕ, G ≤ q - (v + P + (j : ℤ) * N) ∧
      q - (v + (j : ℤ) * N) = N ∧ ∀ i : ℕ, G ≤ q - (v + P + (i : ℤ) * N) → i ≤ j := by
  obtain ⟨j, h₁, h₂, h₃, h₄⟩ := maximal_padding_range hN hP hG hSum hFit
  have hd : N ∣ q - (v + (j : ℤ) * N) := by
    rw [show q - (v + (j : ℤ) * N) = q - v - (j : ℤ) * N by ring]
    exact dvd_sub hGrid (dvd_mul_left _ _)
  obtain ⟨a, ha⟩ := hd
  have he : a = 1 := by
    by_contra! hh
    rcases lt_or_gt_of_ne hh with ht | ht
    · have hh' := mul_nonpos_of_nonneg_of_nonpos hN.le (show a ≤ 0 by omega)
      omega
    · have hh' := mul_le_mul_of_nonneg_left (show 2 ≤ a by omega) hN.le
      rw [mul_comm N 2] at hh'
      omega
  exact ⟨j, h₁, by rw [ha, he, mul_one], h₄⟩

end StarHeight.DeepStop
