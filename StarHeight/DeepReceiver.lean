module

public import StarHeight.DeepJoin
public import StarHeight.DeepIndexCoverage
public import StarHeight.DeepBounds

@[expose] public section

namespace StarHeight.DeepReceiver

open OAI.GeneralizedStarHeight LocalMarkers
open EpisodeTerminal DeepFilter DeepStop DeepCross

variable {α V ι : Type*} [AddCommGroup V]

/-- The geometric verification performed by a deep receiver, before
reading the state and record fields associated with its unique index. -/
structure Read (A : Parameters α V) (P : Positions ι) (C : Scales)
    (J : Finset ι) (early : Finset ℤ) (K : ℤ) (normalizedShift : ι → ℤ)
    (legal : (ℤ → α) → ℤ → Prop) (nextSender : ℤ → Prop)
    (f v : ℤ → α) (k e : ℤ) (wholeEnd : Bool) (i : ι) (kind : Kind) (stop : ℤ) : Prop where
  legal_phase : legal v k
  period : ShortPeriod A.searches.d v
  visible : k + C.G ≤ e
  continuation : AgreesOn f v k (k + C.G)
  index : Decodes C A.clock A.badClock P J early k (observe A f v k e K) i
  stopped : Stops A f ⟨P.row i, P.middle i, normalizedShift i⟩
    (k - P.offset i) C.G e nextSender (observe A f v k e K).mismatch kind stop
  actual_end : kind = .noDisagreement → wholeEnd = true

theorem reads_sender_index {A : Parameters α V} {P : Positions ι} {C : Scales}
    {J : Finset ι} {early : Finset ℤ} {K : ℤ} {normalizedShift : ι → ℤ}
    {legal : (ℤ → α) → ℤ → Prop} {nextSender : ℤ → Prop} {f v : ℤ → α}
    {k e : ℤ} {wholeEnd : Bool} {i j : ι} {kind : Kind} {stop : ℤ}
    (R : Read A P C J early K normalizedShift legal nextSender f v k e wholeEnd i kind stop)
    (hj : j ∈ J) (ht : Retains C A.clock A.badClock P k (observe A f v k e K) j) :
    i = j := decoded_is_sender R.index hj ht

/-- After any number of matching blocks the decoded endpoint rule uses
the transmitting index and the translated sending base. -/
theorem receiver_reconstructs {A : Parameters α V} {P : Positions ι} {C : Scales}
    {J : Finset ι} {early : Finset ℤ} {K : ℤ} {normalizedShift : ι → ℤ}
    {legal : (ℤ → α) → ℤ → Prop} {nextSender : ℤ → Prop} {f v : ℤ → α}
    {k e base j : ℤ} {wholeEnd : Bool} {i sender : ι} {kind : Kind} {stop : ℤ}
    (R : Read A P C J early K normalizedShift legal nextSender f v k e wholeEnd i kind stop)
    (hj : sender ∈ J) (hEll : C.ell ∣ C.N) (hPeriod : A.clock C.N = 0)
    (hK : k = base + P.offset sender + j * C.N)
    (ht : Retains C A.clock A.badClock P (base + P.offset sender) (observe A f v k e K) sender) :
    i = sender ∧ Stops A f ⟨P.row sender, P.middle sender, normalizedShift sender⟩
      (base + j * C.N) C.G e nextSender (observe A f v k e K).mismatch kind stop := by
  have hR : Retains C A.clock A.badClock P k (observe A f v k e K) sender := by
    have he := (retain_insert_blocks C A.clock A.badClock P hEll hPeriod
      (base + P.offset sender) j (observe A f v k e K) sender).mpr ht
    rwa [← hK] at he
  have he := reads_sender_index R hj hR
  subst i
  exact ⟨rfl, (reconstructed_base hK) ▸ R.stopped⟩

end StarHeight.DeepReceiver
