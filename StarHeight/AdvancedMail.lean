module

public import StarHeight.AdvancedTarget
public import StarHeight.Delivery

@[expose] public section

namespace StarHeight.EarlyPlan.Program

open OAI.GeneralizedStarHeight LocalMarkers WordIntervals RightRegular
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeOuter EarlyState Params
open scoped Classical

variable {α M W : Type*} [Monoid M] [Fintype M] [AddCommGroup W] {g K r d N h : ℕ}
  (P : Program α W M g K r d N) (Q : Normalization α P.E.searches.d)

def finiteResidue (r : ℕ) (x : ℤ) : Fin (2^r) :=
  ⟨(x % (2:ℤ)^r).toNat, by
    apply (Int.toNat_lt (Int.emod_nonneg _ (by positivity : (2:ℤ)^r ≠ 0))).mpr
    push_cast
    exact Int.emod_lt_of_pos _ (by positivity)⟩

@[simp] theorem finiteResidue_val (r : ℕ) (x : ℤ) :
    ((finiteResidue r x).val : ℤ) = x % (2:ℤ)^r := Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

/-- The wrap bit compares provisional displacements. The nonperiodic branch
is never used by a certified deep sender. -/
noncomputable def wrapBit (v : ℤ → α) (s t : ℤ) : Bool :=
  if hv : DeepCross.ShortPeriod P.E.searches.d v then
    let w : ShortStream α P.E.searches.d := ⟨v,hv⟩
    decide (Q.provisional w t < Q.provisional w s)
  else false

noncomputable def contactBits (f v : ℤ → α) (s : ℤ) : Bool × Bool :=
  (decide (P.E.normalize v s = s), (P.contactOrigin f s).elim false (fun t => P.wrapBit Q v s t))

theorem contactBits_of_contact {f : ℤ → α} {s t : ℤ} (v : ShortStream α P.E.searches.d)
    (hc : P.contactOrigin f s = some t) :
    P.contactBits Q f v.val s =
      (decide (P.E.normalize v.val s=s),decide (Q.provisional v t < Q.provisional v s)) := by
  simp only [contactBits,hc,Option.elim_some,wrapBit,dite_eq_left v.property]


noncomputable def encodeAdvancedRow (f v : ℤ → α) (s k a : ℤ) : AdvancedRow r :=
  let t := s+a
  ⟨decide (P.E.headFault f t), decide (P.E.η f t ≠ none), decide (P.E.ζ f t ≠ none),
    decide (DeepHead.Near P.E v P.Δ t), decide (s ≤ t+P.I ∧ AgreesOn f v (t+P.I) k),
    decide (P.E.normalize v t = t), P.wrapBit Q v s t, decide (P.markedContact f t),
    fun i j => finiteResidue r ((P.S.band i).read P.S.H f t j-t)⟩

noncomputable def encodeAdvanced (f v : ℤ → α) (s k : ℤ) : AdvancedHead h r :=
  ⟨decide (P.E.normalize v s = s),finiteResidue r (P.E.normalize v s-s),
    fun i => P.encodeAdvancedRow Q f v s k (AdvancedHead.displacement i)⟩

@[simp] theorem encodeAdvanced_row (f v : ℤ → α) (s k a : ℤ) (ha : |a| ≤ h) :
    (P.encodeAdvanced (h := h) Q f v s k).row a = P.encodeAdvancedRow Q f v s k a := by
  simp only [AdvancedHead.row_inside _ _ ha,encodeAdvanced,AdvancedHead.displacement_index]

/-- Interpret a message at the current block's base. The only fresh physical
letters used are in the adjustment seed at the disagreement. -/
noncomputable def advancedReading (v : ShortStream α P.E.searches.d) (f : ℤ → α) (base q : ℤ) : AdvancedReading W :=
  let c := v.template
  let phase := v.phase+base
  let S := Q.phase c
  ⟨P.E.scale,P.E.span,P.E.normalizationBound,((Q.periodMod*Q.endpointMod).lcm c.period : ℕ),Q.lead,
    P.E.lag,P.E.clock,P.E.badClock,q-base,P.E.adjustedAnchor f v.val q-q,
    fun a => Normalization.relativeResidue (Q.periodMod*Q.endpointMod) c.period
      (S.choose (phase+a)-S.choose phase-a)⟩

noncomputable def decodeAdvanced (message : AdvancedHead h r) (f v : ℤ → α) (base q : ℤ) : Option (ℤ×ℤ) :=
  if hv : DeepCross.ShortPeriod P.E.searches.d v then
    (message.target (P.advancedReading Q ⟨v,hv⟩ f base q) P.S).map (fun pair => (pair.1,pair.1-pair.2))
  else none

theorem decodeAdvanced_local (message : AdvancedHead h r) {f f' v : ℤ → α} {k b base q : ℤ}
    (hq : k ≤ q) (hfit : q+P.E.adjustLength ≤ b) (he : AgreesOn f f' k b) :
    P.decodeAdvanced Q message f v base q = P.decodeAdvanced Q message f' v base q := by
  have hAnchor : P.E.adjustedAnchor f v q = P.E.adjustedAnchor f' v q := by
    simp only [adjustedAnchor,P.E.adjustmentSeed_congr (fun i hi hi' => he i (hq.trans hi) (hi'.trans_le hfit))]
  simp only [decodeAdvanced,advancedReading,hAnchor]

theorem encodeAdvanced_copy (f v : ℤ → α) {s k k' : ℤ}
    (he : AgreesOn f v (min k k') (max k k')) :
    P.encodeAdvanced (h := h) Q f v s k = P.encodeAdvanced Q f v s k' := by
  have hp (a : ℤ) : AgreesOn f v a k ↔ AgreesOn f v a k' := by
    constructor
    · intro h i hg hh
      by_cases ht : i < k
      · exact h i hg ht
      · exact he i (min_le_left k k' |>.trans (le_of_not_gt ht)) (hh.trans_le (le_max_right _ _))
    · intro h i hg hh
      by_cases ht : i < k'
      · exact h i hg ht
      · exact he i (min_le_right k k' |>.trans (le_of_not_gt ht)) (hh.trans_le (le_max_left _ _))
  have hr (a : ℤ) : P.encodeAdvancedRow Q f v s k a = P.encodeAdvancedRow Q f v s k' a := by
    simp only [encodeAdvancedRow,hp]
  simp only [encodeAdvanced,hr]

private theorem shift_rep (v : ℤ → α) (a : ℤ) : StreamShift.shift v a = Params.shiftStream v (-a) := by
  funext i
  simp [StreamShift.shift,Params.shiftStream,sub_eq_add_neg]

theorem wrapBit_shift (v : ℤ → α) (s t a : ℤ) :
    P.wrapBit Q (StreamShift.shift v a) (s+a) (t+a) = P.wrapBit Q v s t := by
  rw [shift_rep]
  unfold wrapBit
  by_cases hv : DeepCross.ShortPeriod P.E.searches.d v
  · let w : ShortStream α P.E.searches.d := ⟨v,hv⟩
    have hv' := (Params.shortPeriod_shiftStream (d := P.E.searches.d) v (-a)).mpr hv
    rw [dite_eq_left hv,dite_eq_left hv']
    change decide (Q.provisional (w.shift (-a)) (t+a) < Q.provisional (w.shift (-a)) (s+a)) = _
    simpa only [sub_neg_eq_add] using congrArg₂ (fun x y : ℤ => decide (x<y))
      (Q.provisional_shift w t (-a)) (Q.provisional_shift w s (-a))
  · have hv' := mt ((Params.shortPeriod_shiftStream (d := P.E.searches.d) v (-a)).mp) hv
    simp only [dite_eq_right hv,dite_eq_right hv']

theorem contactBits_shift (H : P.E.Covariant) (f v : ℤ → α) (s a : ℤ) :
    P.contactBits Q (StreamShift.shift f a) (StreamShift.shift v a) (s+a) = P.contactBits Q f v s := by
  simp only [contactBits,H.normalize,add_left_inj,P.contactOrigin_translate H]
  cases P.contactOrigin f s <;> simp only [Option.map_none,Option.elim_none,Option.map_some,Option.elim_some,P.wrapBit_shift]

private theorem markedContact_shift (H : P.E.Covariant) (f : ℤ → α) (s a : ℤ) :
    P.markedContact (StreamShift.shift f a) (s+a) ↔ P.markedContact f s := by
  simp only [markedContact,Scheme.contact_shift H]
  constructor
  · rintro ⟨k,t,m,hc,hm⟩
    obtain ⟨⟨k₀,t₀⟩,h₀,he⟩ := Option.map_eq_some_iff.mp hc
    have ht : t₀+a=t := congrArg Prod.snd he
    subst t
    rw [P.E.η_translate] at hm
    obtain ⟨m₀,hM,_⟩ := Option.map_eq_some_iff.mp hm
    exact ⟨k₀,t₀,m₀,h₀,hM⟩
  · rintro ⟨k,t,m,hc,hm⟩
    exact ⟨k+a,t+a,m+a,by rw [hc];rfl,by rw [P.E.η_translate,hm];rfl⟩

theorem encodeAdvancedRow_shift (H : P.E.Covariant) (f v : ℤ → α) (s k a z : ℤ) :
    P.encodeAdvancedRow Q (StreamShift.shift f z) (StreamShift.shift v z) (s+z) (k+z) a =
      P.encodeAdvancedRow Q f v s k a := by
  let t := s+a
  have ht : s+z+a=t+z := by dsimp [t]; ring
  have hNear : DeepHead.Near P.E (StreamShift.shift v z) P.Δ (t+z) ↔ DeepHead.Near P.E v P.Δ t := by
    unfold DeepHead.Near
    apply exists_congr
    intro x
    rw [show t+z-x=t-x+z by ring,H.normalize,add_left_inj]
  have hPure : AgreesOn (StreamShift.shift f z) (StreamShift.shift v z) (t+z+P.I) (k+z) ↔
      AgreesOn f v (t+P.I) k := by
    rw [add_right_comm t z P.I]
    refine ⟨fun hh i hi hi' => ?_,fun hh => StreamShift.agrees hh z⟩
    rw [←StreamShift.shift_add f z i, ← StreamShift.shift_add v z i]
    exact hh _ (by omega) (by omega)
  have hLow : s+z ≤ t+z+P.I ↔ s ≤ t+P.I := by omega
  simp only [encodeAdvancedRow, ht, P.E.headFault_translate H,P.E.η_translate,P.E.ζ_translate,
    ne_eq,StreamShift.map_none,hNear,hPure,hLow,H.normalize,add_left_inj,P.wrapBit_shift,P.markedContact_shift H,
    EpisodeTerminal.Band.read_translate,add_sub_add_right_eq_sub]
  rfl

theorem encodeAdvanced_shift (H : P.E.Covariant) (f v : ℤ → α) (s k a : ℤ) :
    P.encodeAdvanced (h := h) Q (StreamShift.shift f a) (StreamShift.shift v a) (s+a) (k+a) =
      P.encodeAdvanced Q f v s k := by
  simp only [encodeAdvanced,H.normalize,add_left_inj,add_sub_add_right_eq_sub,P.encodeAdvancedRow_shift Q H]

theorem advancedReading_shift (H : P.E.Covariant) (v : ShortStream α P.E.searches.d) (f : ℤ → α) (base q a : ℤ) :
    P.advancedReading Q (v.shift (-a)) (StreamShift.shift f a) (base+a) (q+a) = P.advancedReading Q v f base q := by
  have ht := v.template_shift (-a)
  let c := v.template
  have hv : (v.shift (-a)).val = StreamShift.shift v.val a := (shift_rep v.val a).symm
  let phase := v.phase+base
  let phase' := (v.shift (-a)).phase+(base+a)
  have hPhase : phase' ≡ phase [ZMOD (c.period:ℤ)] := by
    have hh := (v.phase_shift (-a)).add_right (base+a)
    rw [show v.phase+-a+(base+a)=v.phase+base by ring] at hh
    exact hh
  have hg : ((c.period.gcd Q.endpointMod : ℕ):ℤ) ∣ (c.period:ℤ) := by exact_mod_cast Nat.gcd_dvd_left c.period Q.endpointMod
  have hs₀ := (Q.phase c).stable (hPhase.of_dvd hg)
  have hs₁ (t : ℤ) := (Q.phase c).stable ((hPhase.of_dvd hg).add_right t)
  have hs₀' : (Q.phase v.template).choose ((v.shift (-a)).phase+(base+a)) =
      (Q.phase v.template).choose (v.phase+base) := hs₀
  have hs₁' (t : ℤ) : (Q.phase v.template).choose ((v.shift (-a)).phase+(base+a)+t) =
      (Q.phase v.template).choose (v.phase+base+t) := hs₁ t
  have hc (x : ℤ) : (Q.phase (v.shift (-a)).template).choose x = (Q.phase v.template).choose x :=
    congrArg (fun c => (Q.phase c).choose x) ht
  simp only [advancedReading,ht,hv,P.E.adjustedAnchor_translate f v.val q a H.adjust,
    add_sub_add_right_eq_sub,hc,hs₀',hs₁']


theorem decodeAdvanced_shift (H : P.E.Covariant) (message : AdvancedHead h r) (f v : ℤ → α) (base q a : ℤ) :
    P.decodeAdvanced Q message (StreamShift.shift f a) (StreamShift.shift v a) (base+a) (q+a) =
      P.decodeAdvanced Q message f v base q := by
  unfold decodeAdvanced
  rw [shift_rep]
  by_cases hv : DeepCross.ShortPeriod P.E.searches.d v
  · let w : ShortStream α P.E.searches.d := ⟨v,hv⟩
    have hv' := (Params.shortPeriod_shiftStream (d := P.E.searches.d) v (-a)).mpr hv
    rw [dite_eq_left hv,dite_eq_left hv']
    change (message.target (P.advancedReading Q (w.shift (-a)) _ _ _) _).map _ = _
    rw [P.advancedReading_shift Q H w f base q a]
  · have hv' := mt ((Params.shortPeriod_shiftStream (d := P.E.searches.d) v (-a)).mp) hv
    simp only [dite_eq_right hv,dite_eq_right hv']


/-- Head visibility to the left of a deep cut. The window for a row also
contains the first-family comparisons used by its contact test. -/
structure EncodeWindows (h : ℕ) (s k : ℤ) : Prop where
  span : 0 ≤ P.E.span
  visible : ∀ t, |t-s| ≤ h → P.S.Visible P.A t s k
  localFault : ∀ f f', AgreesOn f f' s k → ∀ t, |t-s| ≤ h+2*P.S.H →
    (P.E.localFault f (t+P.E.lag) ↔ P.E.localFault f' (t+P.E.lag))

set_option maxHeartbeats 900000 in
theorem encodeAdvancedRow_local {f f' v : ℤ → α} {s k a : ℤ} (H : P.EncodeWindows h s k)
    (ha : |a| ≤ h) (he : AgreesOn f f' s k) : P.encodeAdvancedRow Q f v s k a = P.encodeAdvancedRow Q f' v s k a := by
  let t := s+a
  have ht : |t-s| ≤ h := by simpa only [t,add_sub_cancel_left] using ha
  have Ht := H.visible t ht
  have hH := P.S.nonneg
  have hself : |t-t| ≤ 2*P.S.H := by simp; omega
  have hη (u : ℤ) (hu : |u-t| ≤ 2*P.S.H) : P.E.η f u = P.E.η f' u ∧ P.E.ζ f u = P.E.ζ f' u := by
    have hspan : 0 ≤ P.A.span := H.span
    have hSee := Ht.searches u hu 0 (by simpa using hspan)
    rw [add_zero] at hSee
    exact P.A.searches.searches_congr hSee he
  have hfault (u : ℤ) (hu : |u-t| ≤ 2*P.S.H) : P.E.headFault f u ↔ P.E.headFault f' u := by
    apply P.E.headFault_congr H.span (Ht.searches u hu) he
    apply H.localFault f f' he u
    rw [show u-s=(u-t)+(t-s) by ring]
    exact (abs_add_le ..).trans ((add_le_add hu ht).trans (by omega))
  have href (i : Fin 3) (u : ℤ) (j : Bool) (hu : |u-t| ≤ 2*P.S.H) :
      (P.S.band i).read P.S.H f u j = (P.S.band i).read P.S.H f' u j :=
    (P.S.band i).read_congr P.S.H hH (Ht.band i u hu) he j
  have hCmp := P.S.first_compare P.A (s := t) (a := 0) (f := f) (f' := f')
    (fun u hu => by
      have h : P.A.headFault f u ↔ P.A.headFault f' u := hfault u hu
      simpa only [add_zero] using h)
    (fun i u j hu => by simpa only [add_zero] using (href i u j hu).symm)
  have hCont := hCmp.contact (P.S.C.placed_four P.S.move)
  have hContact : P.S.contact P.A f' t = P.S.contact P.A f t := by
    change P.S.contact P.A f' (t+0) = (P.S.contact P.A f t).map _ at hCont
    simpa using hCont
  have hMark : P.markedContact f t ↔ P.markedContact f' t := by
    unfold markedContact
    rw [hContact]
    apply exists_congr
    intro k₀
    apply exists_congr
    intro u
    by_cases hh : P.S.contact P.A f t = some (k₀,u)
    · obtain ⟨hk,hs⟩ := selectedContact_some hh
      have hD := P.S.diameter _ hk _ hs.passes.offset
      rw [show k₀-t-(k₀-u)=u-t by ring] at hD
      have hm := (hη u (hD.trans (by omega))).1
      rw [hm]
    · simp [hh]
  have hPure : (s ≤ t+P.I ∧ AgreesOn f v (t+P.I) k) ↔ (s ≤ t+P.I ∧ AgreesOn f' v (t+P.I) k) := by
    refine and_congr_right fun hs => ⟨fun h x hx hx' => ?_,fun h x hx hx' => ?_⟩
    · exact (he x (hs.trans hx) hx').symm.trans (h x hx hx')
    · exact (he x (hs.trans hx) hx').trans (h x hx hx')
  have h' : P.encodeAdvancedRow Q f v s k a = P.encodeAdvancedRow Q f' v s k a := by
    have hFail : P.E.headFault f (s+a) ↔ P.E.headFault f' (s+a) := hfault t hself
    have hη' : P.E.η f (s+a) = P.E.η f' (s+a) := (hη t hself).1
    have hζ' : P.E.ζ f (s+a) = P.E.ζ f' (s+a) := (hη t hself).2
    have hMark' : P.markedContact f (s+a) ↔ P.markedContact f' (s+a) := hMark
    have hP : (s ≤ (s+a)+P.I ∧ AgreesOn f v ((s+a)+P.I) k) ↔
        (s ≤ (s+a)+P.I ∧ AgreesOn f' v ((s+a)+P.I) k) := hPure
    have hRef' (i j) : (P.S.band i).read P.S.H f (s+a) j = (P.S.band i).read P.S.H f' (s+a) j := href i t j hself
    simp only [encodeAdvancedRow,hFail,hη',hζ',hMark',hP,hRef']
  exact h'

theorem encodeAdvanced_local {f f' v : ℤ → α} {s k : ℤ} (H : P.EncodeWindows h s k)
    (he : AgreesOn f f' s k) : P.encodeAdvanced (h := h) Q f v s k = P.encodeAdvanced Q f' v s k := by
  have hRow (i : Fin (2*h+1)) : P.encodeAdvancedRow Q f v s k (AdvancedHead.displacement i) =
      P.encodeAdvancedRow Q f' v s k (AdvancedHead.displacement i) := by
    apply P.encodeAdvancedRow_local Q H _ he
    unfold AdvancedHead.displacement
    have := i.isLt
    exact abs_le.mpr ⟨by omega,by omega⟩
  simp only [encodeAdvanced,hRow]


/-- The message operations and the two frame maps used by the receiving
algorithm. -/
noncomputable def advancedMail [NeZero j] (S : Sources α j B) (C : ClockTests (Tag M j B) W)
    (β : (Fin j → Entry M) → V M) : Mail α W M (AdvancedHead h r) g K r d N h P where
  front := contactFront (S.plan P.T P.E) P.T P.E β
  completed := completedCorrection (S.plan P.T P.E) P.T P.E C β
  encode := P.encodeAdvanced Q
  decode := P.decodeAdvanced Q
  bit := P.contactBits Q

end StarHeight.EarlyPlan.Program
