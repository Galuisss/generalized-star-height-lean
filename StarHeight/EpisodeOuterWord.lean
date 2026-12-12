module

public import StarHeight.EpisodeOuterReads
public import StarHeight.EpisodeTerminalShift
public import StarHeight.Assembly
public import OAI.Computability.StarHeight.WordStreams

@[expose] public section

namespace StarHeight
namespace EpisodeOuter

open OAI.GeneralizedStarHeight RightRegular WordIntervals EpisodeAlgebra
open scoped Computability Classical

variable {α M W : Type*} [Nonempty α] [Monoid M] [Fintype M] [AddCommGroup W] {g B : ℕ} [NeZero g]

def tailWidth (E : EpisodeTerminal.Parameters α W) : ℤ :=
  E.scale.restartLength - 30*E.scale.width

structure WordReads (A : Plan α M g B) (T : FreeMonoid α →* M)
    (E : EpisodeTerminal.Parameters α W) (C : ClockTests (Tag M g B) W)
    (β : (Fin g → Entry M) → V M) where
  code : EpisodeDecision α
  actual : ∀ w ∈ code.episodes, ∀ f, Realizes w 0 f →
    (E.evaluate f 0).ending = w.length ∧ (E.evaluate f 0).regular = code.kind (w.take code.head)
  exceptional_agrees : ∀ w ∈ code.episodes, ∀ f f', Realizes w 0 f → Realizes w 0 f' →
    (E.exceptional f 0 ↔ E.exceptional f' 0)
  anchor : ∀ w ∈ code.regular, ∀ f f', Realizes w 0 f → Realizes w 0 f' →
    (E.evaluate f 0).anchor = (E.evaluate f' 0).anchor
  geometry : ∀ w ∈ code.regular, 0 ≤ A.earlyEnd ∧
    A.earlyEnd ≤ (w.length : ℤ) - tailWidth E ∧ (w.length : ℤ) - tailWidth E ≤ w.length
  cutRange : ∀ w ∈ code.regular, ∀ role idx a, a ∈ A.offsets role idx →
    A.earlyEnd ≤ A.referenceOrigin 0 + a ∧ A.referenceOrigin 0 + a ≤ (w.length : ℤ) - tailWidth E
  offsets_mod : ∀ role idx a, a ∈ A.offsets role idx → (B : ℤ) ∣ a
  patch : ∀ w ∈ code.regular, ∀ f, Realizes w 0 f →
    A.forward f 0 * A.backward f 0 * product T f (0+A.earlyEnd) (w.length-tailWidth E) =
      product T f (0+A.earlyEnd) (w.length-tailWidth E)
  order : ∀ w ∈ code.regular, ∀ f, Realizes w 0 f → ∀ a, A.mainAnchors f 0 = some a →
    Monotone a ∧ 0+A.earlyEnd ≤ a 0 ∧ a (Fin.last g) ≤ w.length-tailWidth E
  reads : ∀ w ∈ code.regular, ∀ f f', Realizes w 0 f → Realizes w 0 f' →
    A.backward f 0 = A.backward f' 0 ∧ A.prediction f 0 = A.prediction f' 0 ∧
      A.mainAnchors f 0 = A.mainAnchors f' 0
  extra_absent : ∀ f (u : Fin B), (A.references f).right B (A.referenceOrigin 0) = none →
    outerSearch (A.extra f) (A.referenceOrigin 0) u.val = none
  send_local : ∀ w f f', Realizes w 0 f → Realizes w 0 f' → ∀ x tag,
    A.Send T C E.clock β f 0 w.length x tag →
      A.Send T C E.clock β f' 0 w.length x tag
  receive_local : ∀ w f f' k k', Realizes w k f → Realizes w k' f' → ∀ y tag Q,
    A.Receive T E C f k (k+w.length-tailWidth E) (k+w.length) Q y tag →
      ∃ Q', A.Receive T E C f' k' (k'+w.length-tailWidth E) (k'+w.length) Q' y tag
  cover : ∀ w ∈ code.regular, ¬ E.exceptional (EpisodeTerminal.Parameters.streamOf w) 0 →
    ∀ x, ∃ k Q y sender receiver, 0 < k ∧ k ≤ (w.length : ℤ) ∧
      A.Send T C E.clock β (EpisodeTerminal.Parameters.streamOf w) 0 k x sender ∧
      A.Receive T E C (EpisodeTerminal.Parameters.streamOf w) k
        (w.length-tailWidth E) w.length Q y receiver

variable {A : Plan α M g B} {T : FreeMonoid α →* M} {E : EpisodeTerminal.Parameters α W}
  {C : ClockTests (Tag M g B) W} {β : (Fin g → Entry M) → V M}
  (R : WordReads A T E C β)

noncomputable def WordReads.snapshot {w : List α} (hw : w ∈ R.code.regular)
    {f : ℤ → α} (hf : Realizes w 0 f) : Snapshot M g :=
  A.snapshot T f 0 (w.length-tailWidth E) w.length (R.patch w hw f hf) (R.order w hw f hf)

noncomputable def WordReads.baseAt {w : List α} (hw : w ∈ R.code.regular)
    {f : ℤ → α} (hf : Realizes w 0 f) : V M :=
  baseCorrection (R.snapshot hw hf) β
    ((C.offChoice (E.clock ((E.evaluate f 0).anchor-A.referenceOrigin 0))).map
      fun p => (p.1.input,p.2.output))

noncomputable def WordReads.base {w : List α} (hw : w ∈ R.code.regular) : V M :=
  R.baseAt hw (EpisodeTerminal.Parameters.streamOf_realizes w)

omit [Fintype M] [Nonempty α] in
private theorem WordReads.product_agrees {w : List α} {f f' : ℤ → α}
    (hf : Realizes w 0 f) (hf' : Realizes w 0 f')
    {a b : ℤ} (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ w.length) :
    product T f a b = product T f' a b := by
  have h := hf.agrees hf' List.prefix_rfl
  exact product_congr T hab (fun i hi hi' => h i (h0.trans hi) (by simpa using hi'.trans_le hb))

theorem WordReads.baseAt_eq {w : List α} (hw : w ∈ R.code.regular) {f f' : ℤ → α}
    (hf : Realizes w 0 f) (hf' : Realizes w 0 f') : R.baseAt hw hf = R.baseAt hw hf' := by
  obtain ⟨hI,hD,hb⟩ := R.geometry w hw
  obtain ⟨hback,hpred,hA⟩ := R.reads w hw f f' hf hf'
  let d := (w.length : ℤ) - tailWidth E
  have hD' : A.earlyEnd ≤ d := hD
  have hb' : d ≤ w.length := hb
  have hm := WordReads.product_agrees (T := T) hf hf' hI hD' hb'
  have hsearch : (R.snapshot hw hf).search = (R.snapshot hw hf').search := by
    change (A.mainAnchors f 0).map (A.products T f 0 d) =
      (A.mainAnchors f' 0).map (A.products T f' 0 d)
    rw [← hA]
    cases ha : A.mainAnchors f 0 with
    | none => rfl
    | some a =>
      obtain ⟨hord,hlo,hhi⟩ := R.order w hw f hf a ha
      have h0 (i) : 0 ≤ a i := by
        apply hI.trans (le_trans ?_ (hord (Fin.zero_le i)))
        simpa using hlo
      have h1 (i) : a i ≤ w.length := (hord (Fin.le_last i)).trans (hhi.trans hb)
      have hprod : ∀ i : Fin g, product T f (a i.castSucc) (a i.succ) =
          product T f' (a i.castSucc) (a i.succ) := by
        intro i
        exact WordReads.product_agrees (T := T) hf hf' (h0 _) (hord (by change i.val ≤ i.val+1; omega)) (h1 _)
      have hhead : product T f (0+A.earlyEnd) (a 0) = product T f' (0+A.earlyEnd) (a 0) := by
        simpa only [zero_add] using WordReads.product_agrees (T := T) hf hf' hI (by simpa using hlo) (h1 0)
      have htail : product T f (a (Fin.last g)) d = product T f' (a (Fin.last g)) d :=
        WordReads.product_agrees (T := T) hf hf' (h0 _) hhi hb'
      have hentries : (fun i : Fin g => product T f (a i.castSucc) (a i.succ)) =
          (fun i : Fin g => product T f' (a i.castSucc) (a i.succ)) := funext hprod
      simp only [Option.map_some, Plan.products, hentries, htail, hhead, hpred, hback]
  unfold WordReads.baseAt
  rw [R.anchor w hw f f' hf hf']
  cases C.offChoice (E.clock ((E.evaluate f' 0).anchor - A.referenceOrigin 0)) with
  | none =>
    simp [baseCorrection, hsearch]
  | some p =>
    rcases p with ⟨a,b⟩
    change b.output - action M (A.backward f 0 * product T f (0+A.earlyEnd) d) a.input =
      b.output - action M (A.backward f' 0 * product T f' (0+A.earlyEnd) d) a.input
    rw [hback]
    simpa only [zero_add] using congrArg (fun m => b.output - action M (A.backward f' 0 * m) a.input) hm

noncomputable def WordReads.shift (restartShift : List α → V M) (w : List α) : V M :=
  if hw : w ∈ R.code.regular then
    action M (product T (EpisodeTerminal.Parameters.streamOf w) (w.length-tailWidth E) w.length) (R.base hw)
  else restartShift w

theorem WordReads.shift_eq {w : List α} (restartShift : List α → V M)
    (hw : w ∈ R.code.regular) {f : ℤ → α} (hf : Realizes w 0 f) :
    R.shift restartShift w = action M (product T f (w.length-tailWidth E) w.length) (R.baseAt hw hf) := by
  have hh := EpisodeTerminal.Parameters.streamOf_realizes w
  obtain ⟨hI,hD,hb⟩ := R.geometry w hw
  have h0 : 0 ≤ (w.length : ℤ) - tailWidth E := by omega
  rw [WordReads.shift, dite_eq_left hw]
  unfold WordReads.base
  rw [R.baseAt_eq hw hh hf, WordReads.product_agrees (T := T) hh hf h0 hb le_rfl]

theorem WordReads.update_eq {w : List α} (restartShift : List α → V M)
    (hw : w ∈ R.code.regular) {f : ℤ → α} (hf : Realizes w 0 f) (x : V M) :
    A.translated T C E.clock β f 0 (w.length-tailWidth E) w.length (E.evaluate f 0).anchor
      (R.patch w hw f hf) (R.order w hw f hf) x =
        AffineRecovery.affine (linear T) (R.shift restartShift) w x := by
  obtain ⟨hI,hD,hb⟩ := R.geometry w hw
  let d := (w.length : ℤ) - tailWidth E
  have hprod : product T f 0 (0+A.earlyEnd) * product T f (0+A.earlyEnd) d *
      product T f d w.length = T (FreeMonoid.ofList w) := by
    rw [← product_append T f (by simpa) (by simpa using hD), ← product_append T f (by omega) hb]
    have he := realizes_piece hf
    rw [zero_add] at he
    simp only [product, he]
    rfl
  change action M (product T f 0 (0+A.earlyEnd) * product T f (0+A.earlyEnd) d *
      product T f d w.length) x + action M (product T f d w.length) (R.baseAt hw hf) = _
  rw [hprod, ← R.shift_eq restartShift hw hf]
  rfl


def WordReads.skipped : Language α :=
  R.code.restart ⊔ {w | w ∈ R.code.regular ∧ E.exceptional (EpisodeTerminal.Parameters.streamOf w) 0}

theorem WordReads.skipped_sub : R.skipped ≤ R.code.episodes := by
  rintro w (h | h)
  · exact h.1
  · exact h.1.1

def WordReads.P (x : V M) : Language α :=
  {w | 0 < w.length ∧ w.length ≤ R.code.maxLength ∧ ∃ tag,
    ∀ f, Realizes w 0 f → A.Send T C E.clock β f 0 w.length x tag}

def WordReads.Q (y : V M) : Language α :=
  {w | w.length ≤ R.code.maxLength ∧ ∃ tag,
    ∀ f k, Realizes w k f → ∃ Q,
      A.Receive T E C f k (k+w.length-tailWidth E) (k+w.length) Q y tag}

theorem WordReads.finiteP [Finite α] (x : V M) : FinLang (R.P x) :=
  (List.finite_length_le α _).subset fun _ hw => hw.2.1

theorem WordReads.finiteQ [Finite α] (y : V M) : FinLang (R.Q y) :=
  (List.finite_length_le α _).subset fun _ hw => hw.1

private theorem WordReads.regular_actual {f : ℤ → α} {w : List α} {Q b : ℤ}
    (hw : w ∈ R.code.episodes) (hr : Realizes w 0 f)
    (he : E.regularRead f 0 = some (Q,b)) :
    w ∈ R.code.regular ∧ Q = (E.evaluate f 0).anchor ∧ b = (w.length : ℤ) := by
  obtain ⟨hend,hkind⟩ := R.actual w hw f hr
  rw [E.regularRead_evaluate] at he
  have hreg : (E.evaluate f 0).regular = true := by
    by_contra hn
    have hh : (E.evaluate f 0).regular = false := Bool.eq_false_iff.mpr hn
    simp [hh] at he
  have hpair : ((E.evaluate f 0).anchor, (E.evaluate f 0).ending) = (Q,b) := by
    simpa [hreg] using he
  exact ⟨⟨hw,hkind.symm.trans hreg⟩,(congrArg Prod.fst hpair).symm,
    (congrArg Prod.snd hpair).symm.trans hend⟩

/-- Bounded outer factors satisfy the independent-test soundness statement of §2. -/
theorem WordReads.sound (restartShift : List α → V M) :
    SplitSound R.code.episodes (AffineRecovery.affine (linear T) (R.shift restartShift)) R.P R.Q := by
  intro x y es u v hes hu hv hprefix
  obtain ⟨huPos,_,sender,hsend⟩ := hu
  obtain ⟨_,receiver,hrecv⟩ := hv
  cases es with
  | nil =>
    have hh := hprefix.length_le
    simp only [List.flatten_nil, List.length_append, List.length_nil] at hh
    omega
  | cons e fs =>
    let f := EpisodeTerminal.Parameters.streamOf (e :: fs).flatten
    have hs := EpisodeTerminal.Parameters.streamOf_realizes (e :: fs).flatten
    have hE : e ∈ R.code.episodes := hes e (by simp)
    have hEpref : e <+: (e :: fs).flatten := ⟨fs.flatten,rfl⟩
    have her : Realizes e 0 f := hs.prefix hEpref
    have huv : Realizes (u ++ v) 0 f := hs.prefix hprefix
    have hv : Realizes v (u.length : ℤ) f := by simpa only [zero_add] using huv.append_right
    have hsend' := hsend f huv.append_left
    obtain ⟨Q,hrecv'⟩ := hrecv f (u.length : ℤ) hv
    obtain ⟨a,ha,hcut⟩ := hsend'.1
    have hRead := A.true_regular E ha hcut hrecv'.1
    obtain ⟨hReg,hQ,hEnd⟩ := R.regular_actual hE her hRead
    have hlen : (u ++ v).length = e.length := by
      rw [List.length_append]
      exact_mod_cast hEnd
    have heq := prefix_eq_of_length hprefix hEpref hlen
    refine ⟨e,fs,rfl,heq,?_⟩
    rw [hEnd, hQ] at hrecv'
    obtain ⟨hpre,hpost⟩ := R.cutRange e hReg _ _ a ha
    rw [← hcut] at hpre hpost
    have ht := (A.transmission_sound T E C β (by simpa only [zero_add] using hpre) hpost
      (R.patch e hReg f her) (R.order e hReg f her) R.offsets_mod (R.extra_absent f) hsend' hrecv').2
    exact (R.update_eq restartShift hReg her x).symm.trans ht

/-- Every regular episode outside the exceptional set has a bounded outer cut. -/
theorem WordReads.available (restartShift : List α → V M) :
    SplitAvailable R.code.episodes R.skipped (AffineRecovery.affine (linear T) (R.shift restartShift))
      R.P R.Q := by
  intro e he hskip x
  have hReg : e ∈ R.code.regular := by
    have hh : e ∈ R.code.regular ⊔ R.code.restart := R.code.kinds ▸ he
    rcases hh with hh | hh
    · exact hh
    · exact (hskip (Or.inl hh)).elim
  have hExc : ¬ E.exceptional (EpisodeTerminal.Parameters.streamOf e) 0 :=
    fun he => hskip (Or.inr ⟨hReg,he⟩)
  obtain ⟨k,Q,y,sender,receiver,hk,hkb,hS,hR⟩ := R.cover e hReg hExc x
  let f := EpisodeTerminal.Parameters.streamOf e
  have her := EpisodeTerminal.Parameters.streamOf_realizes e
  obtain ⟨u,v,heq,hu,huf,hvf⟩ := realizes_cut her hk.le hkb
  have hEnd : k + (v.length : ℤ) = e.length := by
    rw [← hu, heq, List.length_append, Nat.cast_add]
  obtain ⟨a,ha,hcut⟩ := hS.1
  have hr := A.true_regular E ha hcut hR.1
  obtain ⟨_,hQ,_⟩ := R.regular_actual he her hr
  rw [hQ] at hR
  obtain ⟨hpre,hpost⟩ := R.cutRange e hReg _ _ a ha
  rw [← hcut] at hpre hpost
  have hy := (A.transmission_sound T E C β (by simpa only [zero_add] using hpre) hpost
    (R.patch e hReg f her) (R.order e hReg f her) R.offsets_mod (R.extra_absent f) hS hR).2
  have hG := (R.update_eq restartShift hReg her x).symm.trans hy
  rw [hG, heq]
  refine Language.mem_mul.mpr ⟨u,?_,v,?_,rfl⟩
  · refine ⟨by omega,?_,sender,?_⟩
    · have hlen := R.code.length_bound he
      rw [heq,List.length_append] at hlen
      omega
    · intro f' hf'
      exact R.send_local u f f' huf hf' x sender (hu.symm ▸ hS)
  · refine ⟨?_,receiver,?_⟩
    · have hlen := R.code.length_bound he
      rw [heq,List.length_append] at hlen
      omega
    · intro f' k' hf'
      apply R.receive_local v f f' k k' hvf hf' y receiver (E.evaluate f 0).anchor
      rwa [hEnd]

/-- Supply just the inner language data to assemble the two splittings. -/
noncomputable def WordReads.toSplitting [Finite α] (restartShift : List α → V M)
    (F : Language α) (hF : FinLang F)
    (inner : InnerData R.skipped F (AffineRecovery.affine (linear T) (R.shift restartShift)) (V M × ZMod 2)) :
    Splitting T R.code.episodes where
  code := R.code.code
  finite := R.code.episode_finite
  D := R.skipped
  sub := R.skipped_sub
  shift := R.shift restartShift
  P := R.P
  Q := R.Q
  finP := R.finiteP
  finQ := R.finiteQ
  sound := R.sound restartShift
  available := R.available restartShift
  F := F
  finF := hF
  inner := inner


/-- The skipped language agrees with the physical episode parser at each boundary. -/
theorem WordReads.skipped_parses (H : E.Covariant)
    {w : List α} (hw : w ∈ R.skipped) {f : ℤ → α} {s : ℤ} (hf : Realizes w s f) :
    (E.evaluate f s).ending = s+w.length ∧
      ((E.evaluate f s).regular = false ∨ E.exceptional f s) := by
  let f0 := StreamShift.shift f (-s)
  have h0 : Realizes w 0 f0 := by simpa only [add_neg_cancel] using StreamShift.realizes hf (-s)
  have hf0 : StreamShift.shift f0 s = f := by
    funext i
    dsimp [f0,StreamShift.shift]
    congr 1
    ring
  have he := E.evaluate_translate H f0 0 s
  rw [hf0,zero_add] at he
  have hcanon := EpisodeTerminal.Parameters.streamOf_realizes w
  obtain ⟨hend,hreg⟩ := R.actual w (R.skipped_sub hw) f0 h0
  refine ⟨?_ ,?_⟩
  · rw [he]
    simp only [EpisodeTerminal.Parameters.Result.translate,hend,add_comm]
  · rcases hw with hr | hexc
    · exact Or.inl (he ▸ hreg.trans hr.2)
    · have hh := (R.exceptional_agrees w hexc.1.1 _ _ hcanon h0).mp hexc.2
      have ht := (E.exceptional_translate H f0 0 s).mpr hh
      rw [hf0,zero_add] at ht
      exact Or.inr ht

end EpisodeOuter
end StarHeight
