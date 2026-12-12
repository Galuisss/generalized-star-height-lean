module

public import StarHeight.PowersSchedule

@[expose] public section

namespace StarHeight.Powers
open OAI.GeneralizedStarHeight WordIntervals
open scoped Computability

variable {α M : Type*} [Monoid M] [Finite M]
variable {C : Set (List α)} {L p m N W : ℕ} {f : ℤ → α} {left right : ℤ}
variable {B : Bounds C L p} {S : BinarySumScheme M m} {T : FreeMonoid α →* M}
variable {x : State M} {U : ℤ → State M}

private theorem append_star {A : Language α} {u v : List α}
    (hu : u ∈ A∗) (hv : v ∈ A∗) : u ++ v ∈ A∗ := by
  obtain ⟨us, rfl, hu'⟩ := Language.mem_kstar.mp hu
  obtain ⟨vs, rfl, hv'⟩ := Language.mem_kstar.mp hv
  rw [← List.flatten_append]
  exact Language.join_mem_kstar (by intro w hw; exact (List.mem_append.mp hw).elim (hu' w) (hv' w))

private theorem append_star_mul {A B : Language α} {u v : List α}
    (hu : u ∈ A∗) (hv : v ∈ A∗ * B) : u ++ v ∈ A∗ * B := by
  obtain ⟨s, hs, t, ht, rfl⟩ := Language.mem_mul.mp hv
  exact ⟨u ++ s, append_star hu hs, t, ht, List.append_assoc ..⟩

private theorem letter_star {A : Language α} {u : List α} (hu : u ∈ A) : u ∈ A∗ :=
  Language.mem_kstar.mpr ⟨[u], by simp, by simpa⟩

private theorem piece_bounded {f : ℤ → α} {a b : ℤ} (hab : a ≤ b)
    {K : ℕ} (hK : b - a ≤ K) : (piece f a b).length ≤ K :=
  by exact_mod_cast (length_piece hab).trans_le hK

private theorem start_mono_stop (B : Bounds C L p) {R Q : Mark C L f left right}
    (h : R.start ≤ Q.start) : R.stop ≤ Q.stop :=
  h.lt_or_eq.elim (fun he => (Mark.start_lt_stop_lt B he).le)
    (fun he => by rw [Mark.eq_of_start B he])

private theorem large_lift {w : List α} (hW : piece f left right = w)
    (hRec : w ∈ Recurrent C (largeThreshold p L N) W)
    (hL : L ≤ largeThreshold p L N) {a b : ℤ}
    (ha : left ≤ a) (hb : b ≤ right)
    (H : ∀ R : Mark C L f left right, (largeThreshold p L N : ℤ) ≤ R.stop - R.start →
      R.stop ≤ a ∨ b ≤ R.start) :
    b - a < W :=
  recurrent_gap_lt hW hRec hL (by unfold largeThreshold; omega) ha hb H

private theorem suffix_complete (F : Follows B f left right S T x U)
    (hm : 0 < m) (hN : monoidPeriod M * m ∣ N) (hNpos : 0 < N)
    (hL : L ≤ largeThreshold p L N)
    {w : List α} (hW : piece f left right = w) (hRec : w ∈ Recurrent C (largeThreshold p L N) W)
    {R : Mark C L f left right} (D : SplitCore B S T U R N) :
    piece f D.after right ∈
      (ordinaryLanguage B S T (factorBound W p L N) none none + paddingLanguage C N)∗ *
        ordinaryLanguage B S T (factorBound W p L N) none (some (U right)) := by
  classical
  let K := factorBound W p L N
  let Long (Q : Mark C L f left right) := (largeThreshold p L N : ℤ) ≤ Q.stop - Q.start
  have hM := D.margin_after
  have hpos : (0 : ℤ) ≤ margin p L N := by positivity
  by_cases h : ∃ Q : Mark C L f left right, Long Q ∧ R.start < Q.start
  · obtain ⟨Q, ⟨hQ, hRQ⟩, hfirst⟩ := Mark.exists_first B _ h
    obtain ⟨E⟩ := SplitCore.exists_of_large F hm hN hNpos hQ
    have gap : Q.start - R.stop < W := large_lift hW hRec hL (by
      have := R.start_le; have := R.long; omega)
      (by have := Q.stop_le; have := Q.long; omega) (by
        intro Z hZ
        by_cases hZ' : R.start < Z.start
        · exact .inr (hfirst Z ⟨hZ, hZ'⟩)
        · exact .inl (start_mono_stop B (le_of_not_gt hZ')))
    have hOrder := Mark.core_disjoint B hRQ
    have hab : D.after ≤ E.before := D.after_le_right.trans (hOrder.trans E.left_le_before)
    have hlen : E.before - D.after ≤ (K : ℤ) := by
      have hE := E.margin_before
      unfold K factorBound
      push_cast
      omega
    have hO := ordinary_of_plans F (D.leftBound.trans D.before_le_after)
      (E.before_le_after.trans E.rightBound) D.startPlan E.stopPlan hOrder
    have hmiddle : piece f D.after E.before ∈ ordinaryLanguage B S T K none none :=
      (ordinaryLanguage_iff B S T hab rfl _ _).mpr ⟨piece_bounded hab hlen, hO⟩
    have hrest := suffix_complete F hm hN hNpos hL hW hRec E
    have hpad := E.padding (K := K)
    have htail := append_star_mul hpad hrest
    have hjoined := append_star_mul (letter_star (Or.inl hmiddle :
      piece f D.after E.before ∈ ordinaryLanguage B S T K none none + paddingLanguage C N)) htail
    rw [← piece_append _ E.before_le_after E.rightBound, ← piece_append _ hab (E.before_le_after.trans E.rightBound)] at hjoined
    exact hjoined
  · have hgap : right - R.stop < W :=
      large_lift hW hRec hL (by have := R.start_le; have := R.long; omega)
        le_rfl (by
          intro Q hQ
          exact .inl (start_mono_stop B (le_of_not_gt (fun hlt => h ⟨Q, hQ, hlt⟩))))
    have hlen : right - D.after ≤ (K : ℤ) := by
      unfold K factorBound
      push_cast
      omega
    have hOrd := ordinary_of_plans F (D.leftBound.trans D.before_le_after) le_rfl D.startPlan
      (.endpoint rfl) ((Mark.coreRight_range B R).1.trans R.stop_le)
    have hv : piece f D.after right ∈ ordinaryLanguage B S T K none (some (U right)) :=
      (ordinaryLanguage_iff B S T D.rightBound rfl _ _).mpr ⟨piece_bounded D.rightBound hlen, hOrd⟩
    exact ⟨[], Language.nil_mem_kstar _, _, hv, List.nil_append _⟩
termination_by (right - R.start).toNat
decreasing_by
  have hQb := Q.stop_le
  omega

theorem periodicExpression_complete (F : Follows B f left right S T x U)
    (hm : 0 < m) (hN : monoidPeriod M * m ∣ N) (hNpos : 0 < N)
    (hL : L ≤ largeThreshold p L N) (hab : left ≤ right)
    {w : List α} (hW : piece f left right = w) (hRec : w ∈ Recurrent C (largeThreshold p L N) W) :
    w ∈ periodicExpression B S T (factorBound W p L N) N x (U right) := by
  classical
  let K := factorBound W p L N
  let Long (Q : Mark C L f left right) := (largeThreshold p L N : ℤ) ≤ Q.stop - Q.start
  have hpos : (0 : ℤ) ≤ margin p L N := by positivity
  rw [← hW, periodicExpression, Language.mem_add]
  by_cases h : ∃ R, Long R
  · right
    obtain ⟨R, hR, hfirst⟩ := Mark.exists_first B Long h
    obtain ⟨D⟩ := SplitCore.exists_of_large F hm hN hNpos hR
    have gap : R.start - left < W :=
      large_lift hW hRec hL le_rfl (by have := R.stop_le; have := R.long; omega)
        (fun Q hQ => .inr (hfirst Q hQ))
    have hlen : D.before - left ≤ (K : ℤ) := by
      have hD := D.margin_before
      unfold K factorBound
      push_cast
      omega
    have hO := ordinary_of_plans F le_rfl (D.before_le_after.trans D.rightBound)
      (.endpoint rfl) D.stopPlan (R.start_le.trans (Mark.coreLeft_range B R).1)
    have hu : piece f left D.before ∈ ordinaryLanguage B S T K (some x) none := by
      rw [← F.at_start]
      exact (ordinaryLanguage_iff B S T D.leftBound rfl _ _).mpr ⟨piece_bounded D.leftBound hlen, hO⟩
    have htail := append_star_mul (D.padding (K := K)) (suffix_complete F hm hN hNpos hL hW hRec D)
    rw [← piece_append _ D.before_le_after D.rightBound] at htail
    obtain ⟨mid, hm', suf, hs', he⟩ := Language.mem_mul.mp htail
    refine ⟨piece f left D.before ++ mid, ⟨_, hu, mid, hm', rfl⟩, suf, hs', ?_⟩
    change (piece f left D.before ++ mid) ++ suf = piece f left right
    rw [List.append_assoc, he, ← piece_append _ D.leftBound (D.before_le_after.trans D.rightBound)]
  · left
    have hgap : right - left < W := large_lift hW hRec hL le_rfl le_rfl
      (fun R hR => (h ⟨R, hR⟩).elim)
    have hlen : right - left ≤ (K : ℤ) := by
      unfold K factorBound
      push_cast
      omega
    have hOrd := ordinary_of_plans F le_rfl le_rfl (.endpoint rfl) (.endpoint rfl) hab
    rw [← F.at_start]
    exact (ordinaryLanguage_iff B S T hab rfl _ _).mpr ⟨piece_bounded hab hlen, hOrd⟩

end StarHeight.Powers
