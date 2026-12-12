module

public import StarHeight.PowersSoundness

@[expose] public section

namespace StarHeight.Powers
open OAI.GeneralizedStarHeight WordIntervals PeriodicTemplates
open scoped Computability

variable {α M : Type*} [Monoid M] [Finite M]
variable {C : Set (List α)} {L p m : ℕ} {f : ℤ → α} {left right a b : ℤ}
variable {B : Bounds C L p} {T : FreeMonoid α →* M} {S : BinarySumScheme M m}
variable {x y : State M} {U : ℤ → State M} {K N : ℕ}

theorem split_piece (hab : a ≤ b) {u v : List α} (h : piece f a b = u ++ v) :
    a + u.length ≤ b ∧ piece f a (a + u.length) = u ∧ piece f (a + u.length) b = v := by
  have hlen : b - a = (u.length : ℤ) + v.length := by
    rw [← length_piece hab, h, List.length_append, Nat.cast_add]
  have hR : Realizes (u ++ v) a f := by
    apply realizes_iff_segment.mpr
    have he : ((u ++ v).length : ℤ) = b - a := by rw [List.length_append, Nat.cast_add, hlen]
    have ht : (b - a).toNat = (u ++ v).length := by rw [← he, Int.toNat_natCast]
    rw [← ht]
    exact h
  have he : a + u.length + v.length = b := by omega
  exact ⟨by omega, realizes_piece hR.append_left, by simpa only [he] using realizes_piece hR.append_right⟩

private theorem left_evidence_padding
    (hLN : L ≤ N) (ha : left ≤ a) (hb : b ≤ right) (hab : a ≤ b)
    (Hpad : piece f a b ∈ paddingLanguage C N) (B : Bounds C L p) :
    ∃ R : Mark C L f left right, AfterCut R a := by
  obtain ⟨c, hc, hword⟩ := Hpad
  have hcp := (B.words.primitive c hc).1
  have hlen : b - a = (c.length : ℤ) * N := by
    have he := congrArg List.length hword
    rw [length_wordPower] at he
    exact (length_piece hab).symm.trans (by exact_mod_cast he)
  have hL : (L : ℤ) ≤ b - a := by
    rw [hlen]
    have hh : N ≤ c.length * N := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right N (show 1 ≤ c.length from hcp)
    exact_mod_cast hLN.trans hh
  obtain ⟨R, _, hRa, hRb, hA, _⟩ := Mark.covering_power C hc hcp ha hb hab hL hword
  exact ⟨R, ⟨by omega, hRa, hA⟩⟩

private theorem middle_evidence (B : Bounds C L p) (S : BinarySumScheme M m) (T : FreeMonoid α →* M)
    (hLN : L ≤ N) (ha : left ≤ a) (hab : a ≤ right)
    (pieces : List (List α)) (v : List α) (hW : piece f a right = pieces.flatten ++ v)
    (he : ∀ u ∈ pieces, u ∈ ordinaryLanguage B S T K none none + paddingLanguage C N)
    (hv : v ∈ ordinaryLanguage B S T K none (some y)) :
    ∃ R : Mark C L f left right, AfterCut R a := by
  cases pieces with
  | nil =>
    simp only [List.flatten_nil, List.nil_append] at hW
    exact ((ordinaryLanguage_iff B S T hab hW _ _).mp hv).2.after ha le_rfl
  | cons u pieces =>
    have hU := (Language.mem_add _ _ _).mp (he u List.mem_cons_self)
    simp only [List.flatten_cons, List.append_assoc] at hW
    obtain ⟨hcut, hu, _⟩ := split_piece hab hW
    have hpos : a ≤ a + (u.length : ℤ) := by omega
    rcases hU with hU | hU
    · exact ((ordinaryLanguage_iff B S T hpos hu _ _).mp hU).2.after ha hcut
    · exact left_evidence_padding hLN ha hcut hpos (hu.symm ▸ hU) B

private theorem read_middle (F : Follows B f left right S T x U)
    (hN : monoidPeriod M * m ∣ N) (hLN : L ≤ N) (ha : left ≤ a) (hab : a ≤ right)
    (pieces : List (List α)) (v : List α) (hW : piece f a right = pieces.flatten ++ v)
    (he : ∀ u ∈ pieces, u ∈ ordinaryLanguage B S T K none none + paddingLanguage C N)
    (hv : v ∈ ordinaryLanguage B S T K none (some y))
    (H : Arrived p S f left right C L U a none) : U right = y := by
  induction pieces generalizing a with
  | nil =>
    simp only [List.flatten_nil, List.nil_append] at hW
    exact ((ordinaryLanguage_iff B S T hab hW _ _).mp hv).2.read F ha le_rfl H rfl
  | cons u pieces ih =>
    have hU := (Language.mem_add _ _ _).mp (he u List.mem_cons_self)
    have he' : ∀ u ∈ pieces, u ∈ ordinaryLanguage B S T K none none + paddingLanguage C N :=
      fun u hu => he u (List.mem_cons_of_mem _ hu)
    simp only [List.flatten_cons, List.append_assoc] at hW
    obtain ⟨hcut, hu, hv'⟩ := split_piece hab hW
    have hpos : a ≤ a + (u.length : ℤ) := by omega
    have hnext := middle_evidence B S T hLN (ha.trans hpos) hcut pieces v hv' he' hv
    have hstep : Read p S f left right C L U (a + u.length) none := by
      rcases hU with hU | hU
      · exact ((ordinaryLanguage_iff B S T hpos hu _ _).mp hU).2.read F ha hcut H hnext
      · exact padding_read F hN hLN ha hcut hpos H (hu.symm ▸ hU)
    exact ih (ha.trans hpos) hcut hv' he' hstep

theorem periodicExpression_sound (F : Follows B f left right S T x U)
    (hN : monoidPeriod M * m ∣ N) (hLN : L ≤ N) (hab : left ≤ right)
    {w : List α} (hw : piece f left right = w) (H : w ∈ periodicExpression B S T K N x y) :
    U right = y := by
  rw [periodicExpression, Language.mem_add] at H
  rcases H with H | H
  · exact ((ordinaryLanguage_iff B S T hab hw _ _).mp H).2.read F le_rfl le_rfl ⟨rfl, F.at_start⟩ rfl
  · obtain ⟨_, ⟨u, hu, mid, hmid, rfl⟩, v, hv, rfl⟩ := Language.mem_mul.mp H
    obtain ⟨pieces, rfl, hpieces⟩ := Language.mem_kstar.mp hmid
    rw [List.append_assoc] at hw
    obtain ⟨hcut, hu', hv'⟩ := split_piece hab hw
    have hpos : left ≤ left + (u.length : ℤ) := by omega
    have hnext := middle_evidence B S T hLN hpos hcut pieces v hv' hpieces hv
    have hstep := ((ordinaryLanguage_iff B S T hpos hu' _ _).mp hu).2.read F le_rfl hcut
      ⟨rfl, F.at_start⟩ hnext
    exact read_middle F hN hLN hpos hcut pieces v hv' hpieces hv hstep

end StarHeight.Powers
