module

public import StarHeight.AdvancedSender
public import StarHeight.LateTerm

@[expose] public section

namespace StarHeight.EarlyPlan.Program

open OAI.GeneralizedStarHeight LocalMarkers RightRegular
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeOuter EarlyState DeepHead Params
open scoped Classical

variable {α M W : Type*} [Monoid M] [Fintype M] [AddCommGroup W] {g K r d N h j B : ℕ} [NeZero j]
  (P : Program α W M g K r d N) (Q : Normalization α P.E.searches.d)
  (S : Sources α j B) (C : ClockTests (Tag M j B) W) (β : (Fin j → Entry M) → V M)

/-- A late continuation on the canonical grid has a physically justified
`AdvancedAt` certificate, including its decoded pair. -/
theorem advancedAt_of_sender {f : ℤ → α} {s k q base P₀ : ℤ}
    {legal : (ℤ → α) → ℤ → Prop} {Δ : Set ℤ} {middle : Bool}
    (H : P.E.Covariant) (hNorm : ∀ v s, P.E.normalize v s = Q.normalize v s)
    (v : ShortStream α P.E.searches.d) (m : Message M (AdvancedHead h r) g K r h)
    (B : Sender P.E f v.val legal Δ P.I s P₀ (P.contactOrigin f s) middle)
    (hc : P.S.contact P.A f s = none) (hK : k = P.E.normalize v.val s+P₀)
    (hMail : m.head = P.encodeAdvanced Q f v.val s k)
    (hQ : MarkerSearch.FirstAfter {i | f i ≠ v.val i} k q)
    (aCount : ℕ) (hBase : base = P.E.normalize v.val s+(aCount:ℤ)*N)
    (hCycle : (v.template.period : ℤ) ∣ (aCount:ℤ)*N)
    (hClock : P.E.clock (P.E.normalize v.val s-s) = 0)
    (hLate : P.E.scale.upper ((q-base)%P.E.scale.modulus) ≤ q-base ∧ q-base < P.E.scale.stop)
    (hBefore : k ≤ q-(aCount:ℤ)*N)
    (hRange : 3*P.S.H ≤ h) (hV : P.EncodeWindows h s k)
    (hOverlap : (P.E.searches.d:ℤ)^2+2*P.S.H ≤ P.E.searches.K)
    (hWidth : 3*P.S.H+P.E.normalizationBound ≤ P.E.scale.width)
    (hSlots : ∀ a ∈ P.S.positions, 0 ≤ a ∧ a ≤ P.I) :
    P.AdvancedAt (P.advancedMail Q S C β) m f v.val s base q := by
  have hContact : P.contactOrigin f s = none := by simp [contactOrigin,hc]
  have B' := B
  rw [hContact] at B'
  have hPeriod : Function.Periodic v.val ((aCount:ℤ)*N) := by
    obtain ⟨u,hu⟩ := hCycle
    rw [←v.phase_spec,hu,mul_comm]
    exact (Params.periodic_shiftStream _ _).mpr (v.template.representative.periodic.int_mul u)
  have hBe := P.plain_pivot B hc
  have R := AdvancedTransfer.of_sender P B' hK hc hQ aCount hBase hPeriod hClock hLate hBefore hRange hV hOverlap hWidth hSlots
  have hShift : base-P.E.headBase f s=(aCount:ℤ)*N := by rw [hBase,hBe.2]; ring
  have hPhase (hAll : (Q.phase v.template).all = false) :
      v.phase+base ≡ (Q.phase v.template).choose (v.phase+s) [ZMOD (v.template.period:ℤ)] := by
    have h := Q.phase_of_normalized v s hAll
    have he : v.phase+base ≡ v.phase+Q.normalize v.val s [ZMOD (v.template.period:ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      rw [hBase,hNorm,show v.phase+Q.normalize v.val s-(v.phase+(Q.normalize v.val s+(aCount:ℤ)*N)) =
        -((aCount:ℤ)*N) by ring]
      exact dvd_neg.mpr hCycle
    exact he.trans h
  refine ⟨hBe.2.trans hBe.1.symm,by rw [hShift]; positivity,R.templatePeriod,R.head,
    R.originUnmarked,R.originSeed,R.contact,?_ ,?_⟩
  · exact R.disagreement s (by simp;have := P.S.nonneg;omega) R.originUnmarked
  · change P.decodeAdvanced Q m.head f v.val base q = _
    rw [hMail]
    exact P.decodeAdvanced_correct Q H hNorm v f s k base q hPhase R

end StarHeight.EarlyPlan.Program
