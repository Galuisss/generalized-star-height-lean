module

public import StarHeight.ParamsNormalize
public import StarHeight.ParamsRejection

/-! The one-sided preliminary marker and its behavior on a template. -/

@[expose] public section

open OAI.GeneralizedStarHeight LocalMarkers
open scoped Classical

namespace StarHeight.Params

variable {α : Type*} [Fintype α]

noncomputable def preliminaryMarkers (d K : ℕ) (v : ℤ → α) : Set ℤ :=
  markers d v (priorityList (Alphabet := α) d K)

noncomputable def preliminaryRadius (α : Type*) [Fintype α] (d K : ℕ) : ℤ :=
  radius d K (priorityList (Alphabet := α) d K).length

/-- Move the marker query to the right by its reading radius. -/
noncomputable def oneSidedMarkers (d K : ℕ) (v : ℤ → α) : Set ℤ :=
  {x | x + preliminaryRadius α d K ∈ preliminaryMarkers d K v}

theorem oneSidedMarkers_translate (d K : ℕ) (v : ℤ → α) (a x : ℤ) :
    x ∈ oneSidedMarkers d K (shiftStream v a) ↔ x + a ∈ oneSidedMarkers d K v := by
  change x + preliminaryRadius α d K ∈ markers d (fun i => v (i + a)) _ ↔
    x + a + preliminaryRadius α d K ∈ markers d v _
  rw [LocalMarkers.translate, add_right_comm x]

theorem oneSidedMarkers_local {d K : ℕ} (hd : 0 < d) (hK : 0 < K)
    {v u : ℤ → α} {x : ℤ}
    (h : AgreesOn v u x (x + 2 * preliminaryRadius α d K)) :
    x ∈ oneSidedMarkers d K v ↔ x ∈ oneSidedMarkers d K u := by
  apply LocalMarkers.locality hd hK
  intro i hi hi'
  change x + preliminaryRadius α d K - preliminaryRadius α d K ≤ i at hi
  change i < x + preliminaryRadius α d K + preliminaryRadius α d K at hi'
  exact h i (by omega) (by omega)

theorem oneSidedMarkers_separated (d K : ℕ) (v : ℤ → α) :
    MarkerSearch.Separated (oneSidedMarkers d K v) (d : ℤ) := by
  intro x hx y hy hne
  exact (show (d : ℤ) ≤ |x + preliminaryRadius α d K - (y + preliminaryRadius α d K)| from
    LocalMarkers.separated (priorityList (Alphabet := α) d K)
      (fun u hu => (mem_priorityList u).mp hu) v _ hx _ hy (by omega)).trans_eq (by
        congr 1
        omega)

theorem oneSidedMarkers_periodic {d K : ℕ} {v : ℤ → α} {p : ℤ} (hp : Function.Periodic v p) :
    Function.Periodic (fun x => x ∈ oneSidedMarkers d K v) p := by
  have he : shiftStream v p = v := funext hp
  intro x
  exact propext (by simpa only [he] using (oneSidedMarkers_translate d K v p x).symm)

omit [Fintype α] in
private theorem markers_hasOccur {K d : ℕ} (words : List (Fin K → α))
    {v : ℤ → α} {x : ℤ} (hx : x ∈ markers d v words) :
    ∃ word ∈ words, Occurs v word x := by
  induction words with
  | nil => simp [markers] at hx
  | cons word words ih =>
    rcases (show x ∈ markers d v words ∨ Occurs v word x ∧ _ from hx) with hx | hx
    · obtain ⟨w, hw, h⟩ := ih hx
      exact ⟨w, List.mem_cons_of_mem _ hw, h⟩
    · exact ⟨word, by simp, hx.1⟩

theorem preliminaryMarkers_absent_of_short {d K : ℕ} {v : ℤ → α}
    (h : DeepCross.ShortPeriod d v) : preliminaryMarkers d K v = ∅ := by
  ext x
  constructor
  · intro hx
    obtain ⟨p, hp, hpd, hper⟩ := h
    obtain ⟨w, hw, he⟩ := markers_hasOccur _ hx
    have hbad := (mem_priorityList w).mp hw p hp hpd
    apply hbad
    intro i j hij
    rw [← he i, ← he j, ← hij, Nat.cast_add, ← add_assoc, hper]
  · exact False.elim

private theorem short_seed_of_absence {d K : ℕ} (hd : 2 ≤ d) (hK : d ^ 2 + 1 ≤ K)
    (v : ℤ → α) (x : ℤ) (hn : ∀ y : ℤ, y ∉ preliminaryMarkers d K v) :
    ∃ u : ℤ → α, DeepCross.ShortPeriod d u ∧ AgreesOn v u x (x + K) := by
  let w (i : Fin K) := v (x + i.val)
  have hp : ∃ a, 0 < a ∧ a < d ∧ LocalMarkers.Period w a := by
    by_contra h
    have hs : LocalMarkers.Aperiodic d w := by
      intro a ha had he
      exact h ⟨a, ha, had, he⟩
    have ht := LocalMarkers.occurrence_near (by omega : 0 < d)
      (priorityList (Alphabet := α) d K) v (v := w) (x := x) ((mem_priorityList _).mpr hs)
      (fun _ => rfl)
    obtain ⟨p, hp, _⟩ := ht
    exact hn p hp
  obtain ⟨a, ha, had, hper⟩ := hp
  have hu : a ≤ K := by nlinarith
  obtain ⟨u, hpu, hou⟩ := LocalMarkers.exists_continuation x ha hu hper
  refine ⟨u, ⟨a, ha, had, hpu⟩, ?_⟩
  intro q hq hq'
  let i : Fin K := ⟨(q - x).toNat, by omega⟩
  have he : x + (i.val : ℤ) = q := by dsimp [i]; omega
  have h := hou i
  change u (x + i.val) = v (x + i.val) at h
  rwa [he, eq_comm] at h

/-- If the preliminary marker never fires, the short seed continuations agree
throughout the stream. -/
theorem shortPeriod_of_no_preliminaryMarkers {d K : ℕ} (hd : 2 ≤ d)
    (hK : d ^ 2 + 1 ≤ K) (v : ℤ → α) (h : ∀ x : ℤ, x ∉ preliminaryMarkers d K v) :
    DeepCross.ShortPeriod d v := by
  choose u hu hs using fun x => short_seed_of_absence hd hK v x h
  have hstep (x : ℤ) : u x = u (x + 1) := by
    apply DeepCross.short_agreement (hu x) (hu (x + 1)) (r := d ^ 2) (k := x + 1) le_rfl
    intro q hq hq'
    have hk : (d : ℤ) ^ 2 + 1 ≤ K := by exact_mod_cast hK
    exact (hs x q (by omega) (by push_cast at hq'; linarith)).symm.trans
      (hs (x + 1) q hq (by push_cast at hq'; linarith))
  have he (x : ℤ) : u x = u 0 := by
    induction x using Int.induction_on with
    | zero => rfl
    | succ x ih => exact (hstep _).symm.trans ih
    | pred x ih =>
      have h := hstep (-(x : ℤ) - 1)
      rw [sub_add_cancel] at h
      simpa only [Nat.cast_succ, neg_add, sub_eq_add_neg] using h.trans ih
  have e : v = u 0 := by
    funext x
    have hxK : (0 : ℤ) < K := by
      have hk : 0 < K := by omega
      exact_mod_cast hk
    exact (hs x x (le_refl _) (by omega)).trans (congrFun (he x) x)
  exact e.symm ▸ hu 0

theorem large_template_hits {d K D : ℕ} (hd : 2 ≤ d) (hK : d ^ 2 + 1 ≤ K)
    (c : Template α D) (hc : d ≤ c.period) :
    ∃ x : ℤ, x ∈ oneSidedMarkers d K c.representative.val := by
  by_contra h
  push Not at h
  have hf : ∀ x : ℤ, x ∉ preliminaryMarkers d K c.representative.val := by
    intro x hx
    apply h (x - preliminaryRadius α d K)
    change x - preliminaryRadius α d K + preliminaryRadius α d K ∈ preliminaryMarkers d K _
    rwa [sub_add_cancel]
  obtain ⟨p, hp, hpd, hper⟩ := shortPeriod_of_no_preliminaryMarkers hd hK _ hf
  have hmin : c.period ≤ p := Nat.find_min' (ShortStream.periodExists c.representative) ⟨hp, hper⟩
  omega

/-- Use the fixed finite ordering when selecting a marker rule. -/
noncomputable def preliminaryRule (d K : ℕ) (hd : 2 ≤ d) (hK : 3 * d ^ 2 < K) :
    LocalMarkers.Rule α d K where
  r := preliminaryRadius α d K
  radius_ge := LocalMarkers.radius_ge (by omega) _
  markers := preliminaryMarkers d K
  separated v := LocalMarkers.separated (priorityList (Alphabet := α) d K)
    (fun u hu => (mem_priorityList u).mp hu) v
  locality v u x := LocalMarkers.locality (by omega) (by omega) _ v u x
  translate v a x := LocalMarkers.translate _ v a x
  periodic v x h := by
    by_contra hn
    let seed (i : Fin K) := v (x + i.val)
    have hs : LocalMarkers.Aperiodic d seed := fun a ha had hp => hn ⟨a, ha, had, hp⟩
    obtain ⟨m, hm, hd'⟩ := LocalMarkers.occurrence_near (by omega : 0 < d)
      _ v (v := seed) (x := x) ((mem_priorityList _).mpr hs) (fun _ => rfl)
    have he := abs_lt.mp hd'
    exact h m (by omega) (by omega) hm

end StarHeight.Params
