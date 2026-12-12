module

public import StarHeight.PowersRead
public import StarHeight.PowersComplete

@[expose] public section

namespace StarHeight.Powers
open OAI.GeneralizedStarHeight WordIntervals
open scoped Computability

/-- Theorem 13.1. A threshold independent of the window length suffices for
all monoid fibers on words with recurrent long powers. -/
theorem heightOne {α M : Type*} [Finite α] [Monoid M] [Finite M]
    (C : Set (List α)) (hC : C.Finite) (hRep : Representatives C)
    (T : FreeMonoid α →* M) :
    ∃ L' > 0, ∀ W > 0, ∀ a : M,
      AtMost 1 ({w | T (FreeMonoid.ofList w) = a ∧ w ∈ Recurrent C L' W} : Language α) := by
  classical
  by_cases hEmpty : C = ∅
  · subst C
    exact ⟨1, by decide, fun W _ a => (recurrent_empty_fiber T a 1 W).mono (by decide)⟩
  obtain ⟨c, hc⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
  have hp' := (hRep.primitive c hc).1
  let := (show Nonempty α from ⟨c.get ⟨0, hp'⟩⟩)
  let p : ℕ := hC.toFinset.sup List.length + 1
  have hp : 0 < p := by dsimp [p]; omega
  have hLen : ∀ c ∈ C, c.length ≤ p := by
    intro c hc
    have hm : c ∈ hC.toFinset := hC.mem_toFinset.mpr hc
    have he : c.length ≤ hC.toFinset.sup List.length := Finset.le_sup hm
    exact he.trans (Nat.le_succ _)
  obtain ⟨m, hm, ⟨S⟩⟩ := binarySumScheme_exists M
  let τ := monoidPeriod M
  let L := p * τ + 4 * (p * p) + 1
  have hpτ : (p : ℤ) * (τ : ℤ) + 4 * ((p : ℤ) * p) ≤ L := by
    dsimp [L]
    omega
  have hL : (4 : ℤ) * ((p : ℤ) * p) < L := by
    dsimp [L]
    have h : (0 : ℤ) ≤ (p : ℤ) * τ := by positivity
    omega
  let B : Bounds C L p := ⟨hRep, hp, hLen, hL⟩
  let N := τ * m * (L + 1)
  have hN : monoidPeriod M * m ∣ N := dvd_mul_right _ _
  have hNpos : 0 < N := Nat.mul_pos (Nat.mul_pos monoidPeriod_pos hm) (Nat.succ_pos _)
  have hLN : L ≤ N := by
    have hpos : 1 ≤ τ * m := Nat.mul_pos monoidPeriod_pos hm
    have h := Nat.mul_le_mul_right (L + 1) hpos
    rw [Nat.one_mul] at h
    exact (Nat.le_succ L).trans h
  let L' := largeThreshold p L N
  have hL' : 0 < L' := Nat.succ_pos _
  have hLarge : L ≤ L' := by
    have hV : N ≤ visibleBound L N := by
      unfold visibleBound
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left N (show 1 ≤ L + 2 by omega)
    have hh : visibleBound L N ≤ 2 * visibleBound L N := by omega
    have hhh : 2 * visibleBound L N ≤ p * (2 * visibleBound L N) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2 * visibleBound L N) hp
    have h' : p * (2 * visibleBound L N) ≤ L' := by dsimp [L', largeThreshold]; omega
    exact hLN.trans (hV.trans (hh.trans (hhh.trans h')))
  refine ⟨L', hL', ?_⟩
  intro W _ a
  let E (x y : State M) := periodicExpression B S T (factorBound W p L N) N x y
  let tests : Language α :=
    ⨆ z : State M, E (RightRegular.basis M 1) (RightRegular.basis M a + z) ⊓ E 0 z
  have hExp : ∀ x y, AtMost 1 (E x y) :=
    periodicExpression_height B S T hC _ _
  have hTests : AtMost 1 tests := AtMost.iSup (fun z => (hExp _ _).inf (hExp _ _))
  have he : ({w | T (FreeMonoid.ofList w) = a ∧ w ∈ Recurrent C L' W} : Language α) =
      Recurrent C L' W ⊓ tests := by
    ext w
    change (T (FreeMonoid.ofList w) = a ∧ w ∈ Recurrent C L' W) ↔
      w ∈ Recurrent C L' W ∧ w ∈ tests
    by_cases hRec : w ∈ Recurrent C L' W
    · obtain ⟨f, hf⟩ := realizes_exists w 0
      have hW : piece f 0 w.length = w := by simpa only [Int.zero_add] using realizes_piece hf
      let U (x : State M) (i : ℤ) := scan B f 0 w.length S T x (i - 0).toNat
      have hF (x : State M) : Follows B f 0 w.length S T x (U x) :=
        scan_follows B S T x
      have hle : (0 : ℤ) ≤ w.length := by omega
      have hG (x y : State M) : w ∈ E x y ↔ U x w.length = y := by
        constructor
        · exact periodicExpression_sound (hF x) hN hLN hle hW
        · intro h
          rw [← h]
          exact periodicExpression_complete (hF x) hm hN hNpos hLarge hle hW hRec
      have hAff (x : State M) : U x w.length =
          RightRegular.action M (T (FreeMonoid.ofList w)) x + U 0 w.length := by
        unfold U
        simp only [Int.sub_zero, Int.toNat_natCast]
        have h := scan_affine B S T x hpτ w.length (f := f) (left := 0) (right := w.length)
        rw [Int.zero_add] at h
        have he : WordIntervals.product T f 0 w.length = T (FreeMonoid.ofList w) :=
          congrArg (fun u : List α => T (FreeMonoid.ofList u)) hW
        rwa [he] at h
      constructor
      · rintro ⟨hVal, _⟩
        refine ⟨hRec, Language.mem_iSup.mpr ⟨U 0 w.length, ?_⟩⟩
        change w ∈ E (RightRegular.basis M 1) (RightRegular.basis M a + U 0 w.length) ∧
          w ∈ E 0 (U 0 w.length)
        refine ⟨(hG _ _).mpr ?_, (hG _ _).mpr rfl⟩
        rw [hAff, hVal, RightRegular.action_basis, one_mul]
      · rintro ⟨_, htest⟩
        obtain ⟨z, hz⟩ := Language.mem_iSup.mp htest
        change w ∈ E (RightRegular.basis M 1) (RightRegular.basis M a + z) ∧ w ∈ E 0 z at hz
        have hz₁ := (hG _ _).mp hz.1
        have hz₂ := (hG _ _).mp hz.2
        rw [hAff, hz₂] at hz₁
        exact ⟨(RightRegular.value_recovery M _ _).mp (add_right_cancel hz₁), hRec⟩
    · simp [hRec]
  rw [he]
  exact ((recurrent_height_zero C L' W).mono (by decide)).inf hTests

end StarHeight.Powers
