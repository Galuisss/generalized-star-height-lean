module

public import StarHeight.DeepCross
public import StarHeight.ParamsPhases

/-! Translation-covariant normalization of short-period continuations. -/

@[expose] public section

open OAI.GeneralizedStarHeight
open scoped Classical

namespace StarHeight.Params

variable {α : Type*} {d : ℕ}

def shiftStream (v : ℤ → α) (t : ℤ) : ℤ → α := fun i => v (i + t)

@[simp] theorem shiftStream_zero (v : ℤ → α) : shiftStream v 0 = v := by
  funext i
  simp [shiftStream]

theorem shiftStream_shift (v : ℤ → α) (s t : ℤ) :
    shiftStream (shiftStream v s) t = shiftStream v (s + t) := by
  funext i
  simp only [shiftStream]
  congr 1
  omega

theorem periodic_shiftStream {v : ℤ → α} (t p : ℤ) :
    Function.Periodic (shiftStream v t) p ↔ Function.Periodic v p := by
  constructor
  · intro h i
    have he := h (i - t)
    simp only [shiftStream] at he
    convert he using 1 <;> congr 1 <;> omega
  · intro h i
    unfold shiftStream
    rw [show i + p + t = i + t + p by omega, h]

theorem shortPeriod_shiftStream (v : ℤ → α) (t : ℤ) :
    DeepCross.ShortPeriod d (shiftStream v t) ↔ DeepCross.ShortPeriod d v := by
  simp only [DeepCross.ShortPeriod, periodic_shiftStream]

abbrev ShortStream (α : Type*) (d : ℕ) := {v : ℤ → α // DeepCross.ShortPeriod d v}

namespace ShortStream

def shift (v : ShortStream α d) (t : ℤ) : ShortStream α d :=
  ⟨shiftStream v.val t, (shortPeriod_shiftStream v.val t).mpr v.property⟩

theorem periodExists (v : ShortStream α d) :
    ∃ p : ℕ, 0 < p ∧ Function.Periodic v.val (p : ℤ) := by
  obtain ⟨p, hp, _, hper⟩ := v.property
  exact ⟨p, hp, hper⟩

noncomputable def period (v : ShortStream α d) : ℕ := Nat.find (periodExists v)

theorem period_pos (v : ShortStream α d) : 0 < v.period := (Nat.find_spec (periodExists v)).1

theorem periodic (v : ShortStream α d) : Function.Periodic v.val (v.period : ℤ) :=
  (Nat.find_spec (periodExists v)).2

theorem period_lt (v : ShortStream α d) : v.period < d := by
  obtain ⟨p, hp, hpd, hper⟩ := v.property
  exact (Nat.find_min' (periodExists v) ⟨hp, hper⟩).trans_lt hpd

theorem period_dvd {v : ShortStream α d} {u : ℤ} (h : Function.Periodic v.val u) :
    (v.period : ℤ) ∣ u := by
  have hp : 0 < (v.period : ℤ) := by exact_mod_cast v.period_pos
  let r := u % (v.period : ℤ)
  have hr₀ : 0 ≤ r := Int.emod_nonneg _ hp.ne'
  have hper : Function.Periodic v.val r := by
    have e : r = u - (u / (v.period : ℤ)) * (v.period : ℤ) := by
      dsimp [r]
      have he := Int.emod_add_mul_ediv u (v.period : ℤ)
      rw [mul_comm (v.period : ℤ)] at he
      omega
    rw [e]
    exact h.sub_period (v.periodic.int_mul _)
  have hzero : r = 0 := by
    by_contra he
    have hnat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr₀
    have hmin : v.period ≤ r.toNat := Nat.find_min' (periodExists v)
      ⟨by omega, hnat.symm ▸ hper⟩
    have hlt : r < (v.period : ℤ) := Int.emod_lt_of_pos _ hp
    omega
  exact Int.dvd_of_emod_eq_zero hzero

instance [Finite α] : Finite (ShortStream α d) :=
  Finite.of_injective (fun v : ShortStream α d => fun i : Fin (d ^ 2) => v.val i.val)
    (by
      intro v w e
      apply Subtype.ext
      apply DeepCross.short_agreement v.property w.property (r := d ^ 2) (k := 0) le_rfl
      intro q hq hq'
      have hqz : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq
      have hqn : q.toNat < d ^ 2 := by
        have h : q < (d ^ 2 : ℕ) := by simpa only [zero_add] using hq'
        omega
      have he := congrFun e (⟨q.toNat, hqn⟩ : Fin (d ^ 2))
      simpa only [hqz] using he)

end ShortStream

/-- A template identifies the integer shifts of a short-period stream. -/
def templateSetoid (α : Type*) (d : ℕ) : Setoid (ShortStream α d) where
  r v w := ∃ t : ℤ, v.shift t = w
  iseqv := by
    constructor
    · intro v
      exact ⟨0, Subtype.ext (shiftStream_zero v.val)⟩
    · rintro v w ⟨t, e⟩
      refine ⟨-t, Subtype.ext ?_⟩
      have he := congrArg Subtype.val e
      change shiftStream v.val t = w.val at he
      change shiftStream w.val (-t) = v.val
      rw [← he, shiftStream_shift, add_neg_cancel, shiftStream_zero]
    · rintro u v w ⟨s, h⟩ ⟨t, h'⟩
      refine ⟨s + t, Subtype.ext ?_⟩
      have he := congrArg Subtype.val h
      have he' := congrArg Subtype.val h'
      change shiftStream u.val s = v.val at he
      change shiftStream v.val t = w.val at he'
      change shiftStream u.val (s + t) = w.val
      rw [← shiftStream_shift, he, he']

abbrev Template (α : Type*) (d : ℕ) := Quotient (templateSetoid α d)

namespace Template

noncomputable def representative (t : Template α d) : ShortStream α d := Quotient.out t

noncomputable def period (t : Template α d) : ℕ := t.representative.period

theorem period_pos (t : Template α d) : 0 < t.period := t.representative.period_pos

theorem period_lt (t : Template α d) : t.period < d := t.representative.period_lt

end Template

namespace ShortStream

def template (v : ShortStream α d) : Template α d := Quotient.mk _ v

@[simp] theorem template_shift (v : ShortStream α d) (t : ℤ) :
    (v.shift t).template = v.template :=
  (Quotient.sound (s := templateSetoid α d) ⟨t, rfl⟩).symm

theorem phaseExists (v : ShortStream α d) :
    ∃ q : ℤ, v.template.representative.shift q = v :=
  Quotient.exact (Quotient.out_eq v.template)

noncomputable def phase (v : ShortStream α d) : ℤ := Classical.choose (phaseExists v)

theorem phase_spec (v : ShortStream α d) :
    shiftStream v.template.representative.val v.phase = v.val :=
  congrArg Subtype.val (Classical.choose_spec (phaseExists v))

theorem phase_eq_of_shift_eq (v : ShortStream α d) (x y : ℤ)
    (e : shiftStream v.val x = shiftStream v.val y) : x ≡ y [ZMOD (v.period : ℤ)] := by
  apply Int.modEq_iff_dvd.mpr
  apply v.period_dvd
  intro i
  have he := congrFun e (i - x)
  simp only [shiftStream] at he
  rw [show i - x + x = i by omega, show i - x + y = i + (y - x) by omega] at he
  exact he.symm

theorem phase_shift (v : ShortStream α d) (t : ℤ) :
    (v.shift t).phase ≡ v.phase + t [ZMOD (v.template.period : ℤ)] := by
  apply phase_eq_of_shift_eq v.template.representative
  have e := (v.shift t).phase_spec
  rw [template_shift] at e
  rw [e, ← shiftStream_shift, v.phase_spec]
  rfl

end ShortStream

/-- One standard phase in each residue class, with the option of making
every phase standard for a short template. -/
structure StandardPhase (p Be : ℕ) where
  all : Bool
  choose : ℤ → ℤ
  compatible : ∀ v, choose v ≡ v [ZMOD (Nat.gcd p Be : ℤ)]
  stable : ∀ {x y}, x ≡ y [ZMOD (Nat.gcd p Be : ℤ)] → choose x = choose y

def StandardPhase.isStandard {p Be : ℕ} (S : StandardPhase p Be) (phase : ℤ) : Prop :=
  S.all = true ∨ phase ≡ S.choose phase [ZMOD (p : ℤ)]

namespace StandardPhase

variable {p Be n : ℕ} (S : StandardPhase p Be)

private theorem compatibility (phase : ℤ) :
    (Nat.gcd p Be : ℤ) ∣ S.choose phase - phase :=
  Int.modEq_iff_dvd.mp (S.compatible phase).symm

theorem adjustmentExists (hn : 0 < n) (hB : 0 < Be) (hp : 0 < p) (hcop : n.Coprime p)
    (U phase : ℤ) :
    ∃ α : ℤ, -U - (Nat.lcm (n * Be) p : ℤ) < α ∧ α ≤ -U ∧
      ((n * Be : ℕ) : ℤ) ∣ α ∧ phase + α ≡ S.choose phase [ZMOD (p : ℤ)] :=
  (EpisodeEndpoint.normalize_phase hn hB hp hcop phase (S.choose phase) U (S.compatibility phase)).exists

noncomputable def displacement (hn : 0 < n) (hB : 0 < Be) (hp : 0 < p) (hcop : n.Coprime p)
    (U phase : ℤ) : ℤ :=
  if S.isStandard phase then 0 else Classical.choose (adjustmentExists S hn hB hp hcop U phase)

theorem displacement_bounds (hn : 0 < n) (hB : 0 < Be) (hp : 0 < p) (hcop : n.Coprime p)
    {U phase : ℤ} (hU : 0 ≤ U) :
    -U - (n : ℤ) * Be * p ≤ S.displacement hn hB hp hcop U phase ∧
      S.displacement hn hB hp hcop U phase ≤ 0 := by
  unfold displacement
  split
  · constructor <;> first | positivity | omega | linarith [show 0 ≤ (n : ℤ) * Be * p by positivity]
  · have h := Classical.choose_spec (adjustmentExists S hn hB hp hcop U phase)
    have hl : (Nat.lcm (n * Be) p : ℤ) ≤ (n : ℤ) * Be * p := by
      exact_mod_cast Nat.lcm_le_mul (Nat.mul_pos hn hB) hp
    omega

theorem displacement_dvd (hn : 0 < n) (hB : 0 < Be) (hp : 0 < p) (hcop : n.Coprime p)
    (U phase : ℤ) :
    (Be : ℤ) ∣ S.displacement hn hB hp hcop U phase := by
  unfold displacement
  split
  · exact dvd_zero _
  · have h := Classical.choose_spec (adjustmentExists S hn hB hp hcop U phase)
    exact (show (Be : ℤ) ∣ ((n * Be : ℕ) : ℤ) by push_cast; exact dvd_mul_left _ _).trans h.2.2.1

theorem displacement_modEq (hn : 0 < n) (hB : 0 < Be) (hp : 0 < p) (hcop : n.Coprime p)
    (U : ℤ) {x y : ℤ} (he : x ≡ y [ZMOD (p : ℤ)]) :
    S.displacement hn hB hp hcop U x = S.displacement hn hB hp hcop U y := by
  have hdvd : (Nat.gcd p Be : ℤ) ∣ (p : ℤ) := by exact_mod_cast Nat.gcd_dvd_left p Be
  have eg := he.of_dvd hdvd
  have e := S.stable eg
  have hs : S.isStandard x ↔ S.isStandard y := by
    simp only [isStandard, e]
    exact or_congr_right ⟨fun h => he.symm.trans h, fun h => he.trans h⟩
  unfold displacement
  by_cases h : S.isStandard y
  · rw [ite_eq_left h, ite_eq_left (hs.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun hx => h (hs.mp hx))]
    let a := Classical.choose (adjustmentExists S hn hB hp hcop U x)
    let b := Classical.choose (adjustmentExists S hn hB hp hcop U y)
    have ha := Classical.choose_spec (adjustmentExists S hn hB hp hcop U x)
    have hb := Classical.choose_spec (adjustmentExists S hn hB hp hcop U y)
    have hap : y + a ≡ S.choose y [ZMOD (p : ℤ)] := by
      rw [← e]
      exact (he.add_right a).symm.trans ha.2.2.2
    exact ExistsUnique.unique (EpisodeEndpoint.normalize_phase hn hB hp hcop y (S.choose y) U
      (S.compatibility y)) ⟨ha.1, ha.2.1, ha.2.2.1, hap⟩ hb

end StandardPhase

/-- A normalization on streams obtained by making the phase choice once per
template and applying it at the requested origin. -/
structure Normalization (α : Type*) (d : ℕ) where
  periodMod : ℕ
  endpointMod : ℕ
  lead : ℤ
  periodMod_pos : 0 < periodMod
  endpointMod_pos : 0 < endpointMod
  lead_nonneg : 0 ≤ lead
  coprime : ∀ c : Template α d, periodMod.Coprime c.period
  phase : ∀ c : Template α d, StandardPhase c.period endpointMod

namespace Normalization

variable (N : Normalization α d)

def bound : ℤ := N.lead + (N.periodMod : ℤ) * N.endpointMod * d

noncomputable def offset (c : Template α d) (x : ℤ) : ℤ :=
  (N.phase c).displacement N.periodMod_pos N.endpointMod_pos c.period_pos (N.coprime c) N.lead x

noncomputable def normalize (v : ℤ → α) (s : ℤ) : ℤ :=
  if h : DeepCross.ShortPeriod d v then
    let w : ShortStream α d := ⟨v, h⟩
    s + N.offset w.template (w.phase + s)
  else s

theorem normalize_bounds (v : ℤ → α) (s : ℤ) :
    s - N.bound ≤ N.normalize v s ∧ N.normalize v s ≤ s := by
  unfold normalize
  split
  · rename_i h
    let w : ShortStream α d := ⟨v, h⟩
    let c := w.template
    change s - N.bound ≤ s + N.offset c (w.phase + s) ∧ s + N.offset c (w.phase + s) ≤ s
    have hB := (N.phase c).displacement_bounds N.periodMod_pos N.endpointMod_pos c.period_pos
      (N.coprime c) (phase := w.phase + s) N.lead_nonneg
    change -N.lead - (N.periodMod : ℤ) * N.endpointMod * c.period ≤ N.offset c (w.phase + s) ∧
      N.offset c (w.phase + s) ≤ 0 at hB
    have hc : (c.period : ℤ) ≤ d := by exact_mod_cast c.period_lt.le
    have hProd := mul_le_mul_of_nonneg_left hc
      (show 0 ≤ (N.periodMod : ℤ) * N.endpointMod by positivity)
    unfold bound
    omega
  · have hb : 0 ≤ N.bound := add_nonneg N.lead_nonneg (by positivity)
    omega

theorem normalize_dvd (v : ℤ → α) (s : ℤ) : (N.endpointMod : ℤ) ∣ N.normalize v s - s := by
  unfold normalize
  split
  · rename_i h
    let w : ShortStream α d := ⟨v, h⟩
    let c := w.template
    change _ ∣ s + N.offset c (w.phase + s) - s
    rw [add_sub_cancel_left]
    exact (N.phase c).displacement_dvd N.periodMod_pos N.endpointMod_pos c.period_pos
      (N.coprime c) N.lead (w.phase + s)
  · simp

theorem normalize_translate (v : ℤ → α) (t s : ℤ) :
    N.normalize (shiftStream v t) s = N.normalize v (s + t) - t := by
  by_cases h : DeepCross.ShortPeriod d v
  · let w : ShortStream α d := ⟨v, h⟩
    let c := w.template
    have ht : DeepCross.ShortPeriod d (shiftStream v t) := (shortPeriod_shiftStream v t).mpr h
    simp only [normalize, dite_eq_left ht, dite_eq_left h]
    change s + N.offset (w.shift t).template ((w.shift t).phase + s) =
      s + t + N.offset c (w.phase + (s + t)) - t
    simp only [ShortStream.template_shift]
    have e : (w.shift t).phase + s ≡ w.phase + (s + t) [ZMOD (c.period : ℤ)] := by
      simpa only [add_assoc, add_comm t s] using (w.phase_shift t).add_right s
    have he : N.offset c ((w.shift t).phase + s) = N.offset c (w.phase + (s + t)) :=
      (N.phase c).displacement_modEq N.periodMod_pos N.endpointMod_pos c.period_pos
        (N.coprime c) N.lead e
    rw [he]
    omega
  · have ht : ¬ DeepCross.ShortPeriod d (shiftStream v t) :=
      fun ht => h ((shortPeriod_shiftStream v t).mp ht)
    simp [normalize, h, ht]

theorem normalize_of_standard (v : ShortStream α d) (s : ℤ)
    (h : (N.phase v.template).isStandard (v.phase + s)) :
    N.normalize v.val s = s := by
  simp only [normalize, dite_eq_left v.property]
  change s + N.offset v.template (v.phase + s) = s
  simp [offset, StandardPhase.displacement, h]

end Normalization

end StarHeight.Params
