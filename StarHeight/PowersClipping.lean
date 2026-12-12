module

public import StarHeight.PowersCores

@[expose] public section

namespace StarHeight.Powers.Mark
open OAI.GeneralizedStarHeight LocalMarkers

variable {α : Type*} {C : Set (List α)} {L p : ℕ} {f : ℤ → α}
variable {left right a b : ℤ}

def Visible (a b : ℤ) (R : Mark C L f left right) : Prop :=
  (L : ℤ) ≤ min b R.stop - max a R.start

theorem clip_injective (B : Bounds C L p) (ha : left ≤ a) (hb : b ≤ right)
    {R S : Mark C L f left right} {hR : Visible a b R} {hS : Visible a b S}
    (he : R.clip a b ha hb hR = S.clip a b ha hb hS) : R = S := by
  have hp := congrArg pattern he
  change R.pattern = S.pattern at hp
  have hstart := congrArg start he
  have hstop := congrArg stop he
  change max a R.start = max a S.start at hstart
  change min b R.stop = min b S.stop at hstop
  unfold Visible at hR
  exact eq_of_same_pattern_touch B.words (by omega) (by omega) hp

theorem shared_of_clip (ha : left ≤ a) (hb : b ≤ right)
    {R S : Mark C L f left right} {hR : Visible a b R} {hS : Visible a b S} {x : ℤ}
    (h : Shared (R.clip a b ha hb hR) (S.clip a b ha hb hS) x) :
    Shared R S x := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  change max a R.start < max a S.start at h₁
  change max a S.start ≤ x at h₂
  change x ≤ min b R.stop at h₃
  exact ⟨by omega, by omega, by omega, h₄, h₅⟩

theorem clip_shared (B : Bounds C L p) (ha : left ≤ a) (hb : b ≤ right)
    {R S : Mark C L f left right} {hR : Visible a b R} {hS : Visible a b S} {x : ℤ}
    (h : Shared R S x) (hx : a ≤ x ∧ x ≤ b) :
    Shared (R.clip a b ha hb hR) (S.clip a b ha hb hS) x := by
  have hlt : (R.clip a b ha hb hR).start < (S.clip a b ha hb hS).start := by
    have hle : (R.clip a b ha hb hR).start ≤ (S.clip a b ha hb hS).start := by
      change max a R.start ≤ max a S.start
      exact max_le_max_left a h.1.le
    refine lt_of_le_of_ne hle (fun he => ?_)
    have he' := clip_injective B ha hb (eq_of_start B he)
    have h₁ := h.1
    rw [he'] at h₁
    omega
  refine ⟨hlt, ?_, ?_, h.2.2.2.1, h.2.2.2.2⟩
  · change max a S.start ≤ x
    exact max_le hx.1 h.2.1
  · change x ≤ min b R.stop
    exact le_min hx.2 h.2.2.1

/-- A visible mark is the clip of an ambient maximal mark. -/
theorem exists_clip_eq (ha : left ≤ a) (hb : b ≤ right) (R : Mark C L f a b) :
    ∃ S : Mark C L f left right, ∃ hS : Visible a b S, S.clip a b ha hb hS = R := by
  obtain ⟨S, hw, hp, hs, ht⟩ := extend_exists R ha hb (by omega)
  have hS : Visible a b S := by
    unfold Visible
    rw [ht, hs]
    exact R.long
  refine ⟨S, hS, Mark.ext hs ht hw hp⟩

private theorem starts_of_left_evidence (B : Bounds C L p) (ha : left ≤ a) (hb : b ≤ right)
    {R : Mark C L f left right} (hR : Visible a b R)
    (H : a = left ∨ ∃ I : Mark C L f left right, Visible a b I ∧ I.start ≤ a ∧ I ≠ R) :
    a ≤ R.start := by
  rcases H with rfl | ⟨I, hI, hIa, hne⟩
  · exact R.start_le
  · by_contra! h
    have he : (I.clip a b ha hb hI).start = (R.clip a b ha hb hR).start := by
      change max a I.start = max a R.start
      rw [max_eq_left hIa, max_eq_left h.le]
    exact hne (clip_injective B ha hb (eq_of_start B he))

private theorem stops_of_right_evidence (B : Bounds C L p) (ha : left ≤ a) (hb : b ≤ right)
    {R : Mark C L f left right} (hR : Visible a b R)
    (H : b = right ∨ ∃ I : Mark C L f left right, Visible a b I ∧ b ≤ I.stop ∧ I ≠ R) :
    R.stop ≤ b := by
  rcases H with rfl | ⟨I, hI, hIb, hne⟩
  · exact R.stop_le
  · by_contra! h
    have h₁ : (I.clip a b ha hb hI).stop = (R.clip a b ha hb hR).stop := by
      change min b I.stop = min b R.stop
      rw [min_eq_left hIb, min_eq_left h.le]
    have he : (I.clip a b ha hb hI) = (R.clip a b ha hb hR) := by
      rcases lt_trichotomy (I.clip a b ha hb hI).start (R.clip a b ha hb hR).start with h' | h' | h'
      · have hd := start_lt_stop_lt B h'
        omega
      · exact eq_of_start B h'
      · have hd := start_lt_stop_lt B h'
        omega
    exact hne (clip_injective B ha hb he)

private theorem visible_shared_pred (B : Bounds C L p) (ha : left ≤ a) (hb : b ≤ right)
    {R S : Mark C L f left right} (hR : Visible a b R) {x : ℤ} (h : Shared S R x)
    (H : a = left ∨ ∃ I : Mark C L f left right, Visible a b I ∧ I.start ≤ a ∧ I ≠ R) :
    Visible a b S ∧ (a ≤ x ∧ x ≤ b) := by
  have hRa := starts_of_left_evidence B ha hb hR H
  have hRL := hR
  unfold Visible at hRL
  have h₁ := h.1
  have h₂ := h.2.1
  have h₃ := h.2.2.1
  have hS := S.long
  have hD := overlap_of_lt B h.1
  have hL := B.long
  have h₀ : 0 ≤ (p : ℤ) * p := mul_nonneg (by omega) (by omega)
  refine ⟨?_, by omega, by omega⟩
  unfold Visible
  by_cases hSa : a ≤ S.start
  · omega
  rcases H with h' | ⟨I, hI, hIa, hIR⟩
  · have h'₁ := S.start_le
    omega
  have h₁' : I.start < R.start := by
    apply lt_of_le_of_ne (hIa.trans hRa)
    exact fun he => hIR (eq_of_start B he)
  have hIS : I.start ≤ S.start := by
    by_contra! he
    exact no_between B he h₁' (h₂.trans h₃)
  have hIS' : I.stop ≤ S.stop :=
    hIS.lt_or_eq.elim (fun he => (start_lt_stop_lt B he).le) (fun he => by rw [eq_of_start B he])
  unfold Visible at hI
  omega

private theorem visible_shared_succ (B : Bounds C L p) (ha : left ≤ a) (hb : b ≤ right)
    {R S : Mark C L f left right} (hR : Visible a b R) {x : ℤ} (h : Shared R S x)
    (H : b = right ∨ ∃ I : Mark C L f left right, Visible a b I ∧ b ≤ I.stop ∧ I ≠ R) :
    Visible a b S ∧ (a ≤ x ∧ x ≤ b) := by
  have hRb := stops_of_right_evidence B ha hb hR H
  have hRL := hR
  unfold Visible at hRL
  have h₁ := start_lt_stop_lt B h.1
  have h₂ := h.2.1
  have h₃ := h.2.2.1
  have hS := S.long
  have hD := overlap_of_lt B h.1
  have hL := B.long
  have h₀ : 0 ≤ (p : ℤ) * p := mul_nonneg (by omega) (by omega)
  refine ⟨?_, by omega, by omega⟩
  unfold Visible
  by_cases hSb : S.stop ≤ b
  · omega
  rcases H with h' | ⟨I, hI, hIb, hIR⟩
  · have hi := S.stop_le
    omega
  have hRI : R.start < I.start := by
    rcases lt_trichotomy R.start I.start with he | he | he
    · exact he
    · exact (hIR (eq_of_start B he.symm)).elim
    · have := start_lt_stop_lt B he
      omega
  have hSI : S.start ≤ I.start := by
    by_contra! he
    exact no_between B hRI he (h₂.trans h₃)
  unfold Visible at hI
  omega

/-- Clipping preserves the left core end away from the incident mark. -/
theorem coreLeft_clip (B : Bounds C L p) (ha : left ≤ a) (hb : b ≤ right)
    {R : Mark C L f left right} (hR : Visible a b R)
    (H : a = left ∨ ∃ I : Mark C L f left right, Visible a b I ∧ I.start ≤ a ∧ I ≠ R) :
    (R.clip a b ha hb hR).coreLeft p = R.coreLeft p := by
  classical
  by_cases he : ∃ x, ∃ S, Shared S R x
  · obtain ⟨x, S, hS⟩ := he
    obtain ⟨hv, hx⟩ := visible_shared_pred B ha hb hR hS H
    rw [coreLeft_eq_shared B hS, coreLeft_eq_shared B (clip_shared B ha hb hS hx (hR := hv) (hS := hR))]
  have hl : ¬ ∃ x, ∃ S, Shared S (R.clip a b ha hb hR) x := by
    rintro ⟨x, S, hS⟩
    obtain ⟨T, hT, rfl⟩ := exists_clip_eq (left := left) (right := right) ha hb S
    exact he ⟨x, T, shared_of_clip ha hb hS⟩
  rw [coreLeft, dite_eq_right hl, coreLeft, dite_eq_right he]
  simp only [alignUp, clip, max_eq_right (starts_of_left_evidence B ha hb hR H)]

/-- Clipping preserves the right core end away from the incident mark. -/
theorem coreRight_clip (B : Bounds C L p) (ha : left ≤ a) (hb : b ≤ right)
    {R : Mark C L f left right} (hR : Visible a b R)
    (H : b = right ∨ ∃ I : Mark C L f left right, Visible a b I ∧ b ≤ I.stop ∧ I ≠ R) :
    (R.clip a b ha hb hR).coreRight p = R.coreRight p := by
  classical
  by_cases he : ∃ x, ∃ S, Shared R S x
  · obtain ⟨x, S, hS⟩ := he
    obtain ⟨hv, hx⟩ := visible_shared_succ B ha hb hR hS H
    rw [coreRight_eq_shared B hS, coreRight_eq_shared B (clip_shared B ha hb hS hx (hR := hR) (hS := hv))]
  have hr : ¬ ∃ x, ∃ S, Shared (R.clip a b ha hb hR) S x := by
    rintro ⟨x, S, hS⟩
    obtain ⟨T, hT, rfl⟩ := exists_clip_eq (left := left) (right := right) ha hb S
    exact he ⟨x, T, shared_of_clip ha hb hS⟩
  rw [coreRight, dite_eq_right hr, coreRight, dite_eq_right he]
  simp only [alignDown, clip, min_eq_right (stops_of_right_evidence B ha hb hR H)]

end StarHeight.Powers.Mark
