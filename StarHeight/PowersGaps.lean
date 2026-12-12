module

public import StarHeight.PowersContacts

@[expose] public section

namespace StarHeight.Powers
open OAI.GeneralizedStarHeight LocalMarkers WordIntervals

variable {α : Type*} {C : Set (List α)} {L p : ℕ} {f : ℤ → α}
variable {left right a b : ℤ}

theorem Mark.covering_interval {u : List α} (ha : left ≤ a) (hb : b ≤ right) (hab : a ≤ b)
    (hL : (L : ℤ) ≤ b - a) (h : piece f a b = u) (hu : PeriodicInterval C u) :
    ∃ R : Mark C L f left right, R.start ≤ a ∧ b ≤ R.stop := by
  obtain ⟨c, hc, hcp, z, hz⟩ := hu
  let g := repetition c hcp 0
  have hlen := length_piece (f := f) hab
  rw [h] at hlen
  have h₂ : piece g z (z + u.length) = u := by
    rw [piece, add_sub_cancel_left, Int.toNat_natCast]
    exact hz.symm
  obtain ⟨D⟩ := WindowTranslation.of_piece_eq hab (show z ≤ z + u.length by omega) (h.trans h₂.symm)
  have hshift : D.shift = z - a := by have := D.left_eq; omega
  let phase := (a - z) % (c.length : ℤ)
  have hagree : AgreesOn f (repetition c hcp phase) a b := by
    intro i hi hi'
    have hp := WindowTranslation.repetition_translate c hcp 0 (a - z) (i + D.shift)
    have hp' : i + D.shift + (a - z) = i := by omega
    rw [zero_add, hp'] at hp
    exact (D.agrees i hi hi').symm.trans hp.symm
  let I : Mark C L f a b := {
    start := a
    stop := b
    word := c
    word_mem := hc
    word_pos := hcp
    phase := phase
    phase_nonneg := Int.emod_nonneg _ (by omega)
    phase_lt := Int.emod_lt_of_pos _ (by omega)
    start_le := le_rfl
    stop_le := le_rfl
    long := hL
    agrees := hagree
    left_max := .inl rfl
    right_max := .inl rfl }
  have ⟨R, _, _, hs, ht⟩ := Mark.extend_exists I ha hb (by omega)
  change max _ _ = a at hs
  change min _ _ = b at ht
  exact ⟨R, by omega, by omega⟩

theorem recurrent_window {w : List α} {L' B : ℕ} (hW : piece f left right = w)
    (hRec : w ∈ Recurrent C L' B) (hL : L ≤ L') (ha : left ≤ a) (hb : b ≤ right)
    (hgap : (B : ℤ) ≤ b - a) :
    ∃ R : Mark C L f left right, (L' : ℤ) ≤ R.stop - R.start ∧
      ∃ i j : ℤ, a ≤ i ∧ j ≤ b ∧ R.start ≤ i ∧ j ≤ R.stop ∧ j - i = L' := by
  let e := a + (B : ℤ)
  have he : e ≤ b := by dsimp [e]; omega
  let v := piece f a e
  have hvlen_Z : (v.length : ℤ) = B := by
    change (List.length (piece f a e) : ℤ) = B
    rw [length_piece (by dsimp [e]; omega)]
    dsimp [e]
    omega
  have hvlen : v.length = B := by exact_mod_cast hvlen_Z
  have hvi : v <:+: w := by
    refine ⟨piece f left a, piece f e right, ?_⟩
    rw [← hW]
    change piece f left a ++ piece f a e ++ piece f e right = _
    rw [← piece_append _ ha (by dsimp [e]; omega), ← piece_append _ (by dsimp [e]; omega)
      (he.trans hb)]
  obtain ⟨u, hui, hulen, hPer⟩ := hRec v hvi hvlen
  obtain ⟨pre, suf, h₁⟩ := hui
  have hvr : Realizes v a f := by
    apply realizes_iff_segment.mpr
    change segment f a v.length = piece f a e
    rw [piece, ← length_piece (by dsimp [e]; omega : a ≤ e), Int.toNat_natCast]
  rw [← h₁] at hvr
  have hur := hvr.append_left.append_right
  let i := a + (pre.length : ℤ)
  let j := i + (u.length : ℤ)
  have hu₀ : piece f i j = u := realizes_piece hur
  have hij : j ≤ e := by
    have hlen := congrArg List.length h₁
    simp only [List.length_append] at hlen
    have hlen' : (pre.length : ℤ) + u.length + suf.length = B := by
      exact_mod_cast hlen.trans hvlen
    dsimp [i, j, e]
    omega
  have hia : a ≤ i := by dsimp [i]; omega
  have hjb : j ≤ b := hij.trans he
  have hlen : j - i = (L' : ℤ) := by dsimp [j]; rw [hulen]; omega
  obtain ⟨R, hR₁, hR₂⟩ := Mark.covering_interval (L := L)
    (ha.trans hia) (hjb.trans hb) (by dsimp [j]; omega) (by rw [hlen]; exact_mod_cast hL) hu₀ hPer
  exact ⟨R, by omega, i, j, hia, hjb, hR₁, hR₂, hlen⟩

theorem recurrent_gap_lt {w : List α} {L' B : ℕ} (hW : piece f left right = w)
    (hRec : w ∈ Recurrent C L' B) (hL : L ≤ L') (hL' : 0 < L')
    (ha : left ≤ a) (hb : b ≤ right)
    (H : ∀ R : Mark C L f left right, (L' : ℤ) ≤ R.stop - R.start → R.stop ≤ a ∨ b ≤ R.start) :
    b - a < B := by
  by_contra! h
  obtain ⟨R, hR, i, j, h₁, h₂, h₃, h₄, h₅⟩ := recurrent_window hW hRec hL ha hb h
  rcases H R hR with h | h <;> omega

theorem Mark.finite (B : Bounds C L p) : Finite (Mark C L f left right) := by
  let starts := Finset.Icc left right
  let encode (R : Mark C L f left right) : {i // i ∈ starts} :=
    ⟨R.start, Finset.mem_Icc.mpr ⟨R.start_le, by have := R.stop_le; have := R.long; omega⟩⟩
  exact Finite.of_injective encode (fun _ _ h => Mark.eq_of_start B (congrArg Subtype.val h))

theorem Mark.exists_first (B : Bounds C L p) (P : Mark C L f left right → Prop)
    (h : ∃ R, P R) :
    ∃ R, P R ∧ ∀ S, P S → R.start ≤ S.start := by
  classical
  have := Mark.finite (f := f) (left := left) (right := right) B
  let := Fintype.ofFinite (Mark C L f left right)
  let candidates := (Finset.univ.filter P).image Mark.start
  obtain ⟨R, hR⟩ := h
  have hMem : R.start ∈ candidates := Finset.mem_image.mpr
    ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩, rfl⟩
  let minStart := candidates.min' ⟨_, hMem⟩
  obtain ⟨Q, hQ, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem candidates ⟨_, hMem⟩)
  refine ⟨Q, (Finset.mem_filter.mp hQ).2, ?_⟩
  intro S hS
  rw [hmin]
  exact Finset.min'_le candidates _ (Finset.mem_image.mpr
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, rfl⟩)

end StarHeight.Powers
