module

public import StarHeight.PowersOrdinary
public import StarHeight.PowersPending

@[expose] public section

namespace StarHeight.Powers
open OAI.GeneralizedStarHeight WordIntervals PeriodicTemplates

variable {α M : Type*} [Monoid M] [Finite M]
variable {C : Set (List α)} {L p m : ℕ} {f : ℤ → α} {left right a b : ℤ}
variable {B : Bounds C L p} {T : FreeMonoid α →* M} {S : BinarySumScheme M m}
variable {x : State M} {U : ℤ → State M}

/-- The invariant at a true left endpoint or after reading the left side of a cut. -/
def Arrived (p : ℕ) (S : BinarySumScheme M m) (f : ℤ → α) (left right : ℤ)
    (C : Set (List α)) (L : ℕ) (U : ℤ → State M) (a : ℤ) : Option (State M) → Prop
  | some x => a = left ∧ U a = x
  | none => ∃ R : Mark C L f left right, Pending p S U R a

/-- The evidence supplied by the next factor or the true right endpoint. -/
def Leaves (f : ℤ → α) (left right : ℤ) (C : Set (List α)) (L : ℕ)
    (b : ℤ) : Option (State M) → Prop
  | some _ => b = right
  | none => ∃ Q : Mark C L f left right, AfterCut Q b

/-- The invariant after an ordinary or padding factor. -/
def Read (p : ℕ) (S : BinarySumScheme M m) (f : ℤ → α) (left right : ℤ)
    (C : Set (List α)) (L : ℕ) (U : ℤ → State M) (b : ℤ) : Option (State M) → Prop
  | some y => U b = y
  | none => ∃ R : Mark C L f left right, Pending p S U R b

private theorem Initial.lift (B : Bounds C L p) {start R i z} (I : Initial p f a b C L S T start R i z)
    (ha : left ≤ a) (hb : b ≤ right)
    (H : Arrived p S f left right C L U a start) :
    ∃ P : Option (Mark C L f left right),
      (P = none → a = left ∧ i = a ∧ U i = z ∧ R = none) ∧
      ∀ R', P = some R' → ∃ hR : Mark.Visible a b R',
        R = some (R'.clip a b ha hb hR) ∧
          Mark.Visible a b R' ∧ R'.start ≤ a ∧ R'.coreLeft p ≤ a ∧ a < R'.coreRight p ∧
          i = (R'.clip a b ha hb hR).coreRight p ∧
          ∃ q : ℕ, i - a = (R'.word.length : ℤ) * q ∧
            cutRight S (monoidPeriod M) (T (FreeMonoid.ofList R'.word)) z q ∧
            ∃ Q : Mark C L f left right, Pending p S U Q a ∧ AfterCut R' a := by
  cases I with
  | endpoint z =>
    exact ⟨none, fun _ => ⟨H.1, rfl, H.2, rfl⟩, by simp⟩
  | cut R ha' hal hcount hTest =>
    obtain ⟨R', hR', rfl, hAfter⟩ := lift_initial_mark ha hb ha' hal
    obtain ⟨Q, hQ⟩ := H
    have hf := Mark.contact_core_bounds B hQ.1.long hAfter.long hQ.1.inside hAfter.inside
      hQ.1.aligned hAfter.aligned
    have hrange := Mark.coreRight_range B R'
    have hL := B.long
    have hp : (1 : ℤ) ≤ p := by exact_mod_cast B.pos
    have hpp : (p : ℤ) ≤ p * p := by nlinarith
    refine ⟨some R', by simp, ?_⟩
    intro K hK
    cases Option.some.inj hK
    refine ⟨hR', rfl, hR', hAfter.inside, hf.1, ?_, rfl, _, hcount, hTest, Q, hQ, hAfter⟩
    have := hAfter.long
    omega

omit [Monoid M] [Finite M] in
private theorem Final.lift (B : Bounds C L p) {stop Q j z} (I : Final p f a b C L S stop Q j z)
    (ha : left ≤ a) (hb : b ≤ right)
    (H : Leaves f left right C L b stop) :
    ∃ P : Option (Mark C L f left right),
      (P = none → b = right ∧ j = b ∧ stop = some z ∧ Q = none) ∧
      ∀ R', P = some R' → ∃ hR : Mark.Visible a b R',
        Q = some (R'.clip a b ha hb hR) ∧
          Mark.Visible a b R' ∧ b ≤ R'.stop ∧ b ≤ R'.coreRight p ∧ R'.coreLeft p < b ∧
          j = (R'.clip a b ha hb hR).coreLeft p ∧
          ∃ s : ℕ, b - j = (R'.word.length : ℤ) * s ∧
            cutLeft S (monoidPeriod M) z s ∧ BeforeCut R' b ∧ stop = none := by
  cases I with
  | endpoint z =>
    exact ⟨none, fun _ => ⟨H, rfl, rfl, rfl⟩, by simp⟩
  | cut R hb' hal hcount hTest =>
    obtain ⟨R', hR', rfl, hBefore⟩ := lift_final_mark ha hb hb' hal
    obtain ⟨P, hP⟩ := H
    have hf := Mark.contact_core_bounds B hBefore.long hP.long hBefore.inside hP.inside
      hBefore.aligned hP.aligned
    have hrange := Mark.coreLeft_range B R'
    have hL := B.long
    have hp : (1 : ℤ) ≤ p := by exact_mod_cast B.pos
    have hpp : (p : ℤ) ≤ p * p := by nlinarith
    refine ⟨some R', by simp, ?_⟩
    intro K hK
    cases Option.some.inj hK
    refine ⟨hR', rfl, hR', hBefore.inside, hf.2, ?_, rfl, _, hcount, hTest, hBefore, rfl⟩
    have := hBefore.long
    omega

theorem Ordinary.read (F : Follows B f left right S T x U)
    {start stop : Option (State M)} (ha : left ≤ a) (hb : b ≤ right)
    (O : Ordinary B S T f a b start stop) (H : Arrived p S f left right C L U a start)
    (H' : Leaves f left right C L b stop) :
    Read p S f left right C L U b stop := by
  obtain ⟨i, j, z, z', R, Q, hI, hF, hd, hW⟩ := O
  obtain ⟨P, hP₀, hP₁⟩ := Initial.lift B hI ha hb H
  obtain ⟨K, hK₀, hK₁⟩ := Final.lift B hF ha hb H'
  let D : Frame B f left right a b := {
    left_le := ha
    right_le := hb
    head := P
    tail := K
    head_none := fun h => (hP₀ h).1
    tail_none := fun h => (hK₀ h).1
    head_some := fun R' h => by
      obtain ⟨_, _, hv, hs, h₁, h₂, _⟩ := hP₁ R' h
      exact ⟨hv, hs, h₁, h₂⟩
    tail_some := fun R' h => by
      obtain ⟨_, _, hv, hs, h₁, h₂, _⟩ := hK₁ R' h
      exact ⟨hv, hs, h₁, h₂⟩
    different := fun R' h h' => by
      obtain ⟨hR, hR', _⟩ := hP₁ R' h
      obtain ⟨hR'', hQ', _⟩ := hK₁ R' h'
      exact hd _ hR' hQ' }
  have hStart : i = D.innerLeft ∧ U i = z := by
    cases h : P with
    | none =>
      obtain ⟨_, hi, hu, _⟩ := hP₀ h
      exact ⟨by simpa only [Frame.innerLeft, D, h, Option.elim] using hi, hu⟩
    | some R' =>
      obtain ⟨hR, _, _, _, _, _, hi, q, hcount, hTest, Q', hQ', hAfter⟩ := hP₁ R' h
      have hDiff : D.tail ≠ some R' := D.different R' h
      rw [D.clipped_right hR hDiff] at hi
      have hu := hQ'.finish F hAfter (q := q) (by rwa [hi] at hcount) hTest
      exact ⟨by simpa only [Frame.innerLeft, D, h, Option.elim] using hi, hi.symm ▸ hu⟩
  have hEnd : j = D.innerRight := by
    cases h : K with
    | none => simpa only [Frame.innerRight, D, h, Option.elim] using (hK₀ h).2.1
    | some R' =>
      obtain ⟨hR, _, _, _, _, _, hj, _⟩ := hK₁ R' h
      have hDiff : D.head ≠ some R' := fun hp => D.different R' hp h
      rw [D.clipped_left hR hDiff] at hj
      simpa only [Frame.innerRight, D, h, Option.elim] using hj
  have hu := (D.walk_lift hStart.1.ge hEnd.le hW).follows F hStart.2
  cases h : K with
  | none =>
    obtain ⟨_, hj, hs, _⟩ := hK₀ h
    rw [hs]
    exact hj ▸ hu
  | some R' =>
    obtain ⟨_, _, _, _, _, _, _, s, hcount, hTest, hBefore, hs⟩ := hK₁ R' h
    have hj : j = R'.coreLeft p := by
      simpa only [Frame.innerRight, D, h, Option.elim] using hEnd
    rw [hj] at hcount hu
    rw [hs]
    exact ⟨R', hBefore, s, hcount, hu.symm ▸ hTest⟩

theorem Ordinary.after {stop : Option (State M)} (ha : left ≤ a) (hb : b ≤ right)
    (O : Ordinary B S T f a b none stop) :
    ∃ R : Mark C L f left right, AfterCut R a := by
  obtain ⟨_, _, _, _, _, _, hI, _⟩ := O
  cases hI with
  | cut R hA hAl _ _ =>
    obtain ⟨R', _, _, h⟩ := lift_initial_mark ha hb hA hAl
    exact ⟨R', h⟩

theorem padding_read (F : Follows B f left right S T x U)
    {N : ℕ} (hN : monoidPeriod M * m ∣ N) (hLN : L ≤ N)
    (ha : left ≤ a) (hb : b ≤ right) (hab : a ≤ b)
    (H : Arrived p S f left right C L U a none)
    (Hpad : piece f a b ∈ paddingLanguage C N) :
    Read p S f left right C L U b none := by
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
  obtain ⟨R, rfl, hRa, hRb, hA, hB⟩ := Mark.covering_power C hc hcp ha hb hab hL hword
  obtain ⟨Q, hQ⟩ := H
  have Hafter : AfterCut R a := ⟨by omega, hRa, hA⟩
  have Hbefore : BeforeCut R b := ⟨by omega, hRb, hB⟩
  exact ⟨R, Hbefore, (hQ.enter F Hafter).pad hN hlen⟩

end StarHeight.Powers
