module

public import StarHeight.GroupLengthPackets
public import StarHeight.Peel

@[expose] public section

namespace StarHeight
open List OAI.GeneralizedStarHeight.PeriodicTemplates
open scoped Computability

universe u
variable {α A : Type u} {B : Language A} {R b : ℕ}

theorem length_flatMap_le_mul {α β : Type*} (vs : List α) (f : α → List β) (n : ℕ)
    (h : ∀ a ∈ vs, (f a).length ≤ n) : (vs.flatMap f).length ≤ vs.length * n := by
  induction vs with
  | nil => simp
  | cons a vs ih =>
    have ha := h a List.mem_cons_self
    have hrest := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem decode_length_upper {b : ℕ} (hB : ∀ c ∈ B, List.length c ≤ b) (w : List (Codeword B)) :
    (decode B w).length ≤ w.length * b := by
  induction w with
  | nil => simp
  | cons c w ih =>
    have h := hB _ c.property
    rw [decode_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem decode_length_lower (hB : IsPrefixCode B) (w : List (Codeword B)) :
    w.length ≤ (decode B w).length := by
  induction w with
  | nil => simp
  | cons c w ih =>
    have h := List.length_pos_of_ne_nil (fun he => hB.nonempty (he ▸ c.property))
    rw [decode_cons, List.length_append, List.length_cons]
    omega

namespace CountTower

variable (T : CountTower α R A)

theorem wordRep_cons (a : A) (w : List A) : T.wordRep (a :: w) = T.labelRep a ++ T.wordRep w :=
  rfl

theorem wordRep_length_lower (w : List A) : w.length ≤ (T.wordRep w).length := by
  induction w with
  | nil => simp [wordRep]
  | cons a w ih =>
    have hp := List.length_pos_of_ne_nil (fun he =>
      T.labelLanguage_isLabelCode.1 a (he ▸ T.labelRep_mem a))
    rw [wordRep_cons, List.length_cons, List.length_append]
    omega

private theorem wordRep_length_upper_of_labels {k : ℕ} (h : ∀ a, (T.labelRep a).length ≤ k)
    (w : List A) : (T.wordRep w).length ≤ w.length * k := by
  induction w with
  | nil => simp [wordRep]
  | cons a w ih =>
    rw [wordRep_cons, List.length_cons, List.length_append, Nat.succ_mul]
    exact Nat.add_le_add (h a) ih |>.trans_eq (Nat.add_comm ..)

theorem step_wordRep_as_packetRead {B : Language A} (hB : IsPrefixCode B) (z : Codeword B)
    (w : List (PacketLabel (Codeword B) R z)) :
    (T.step B hB z).wordRep w = T.wordRep (decode B (packetRead z w)) := by
  have hpow (q : ℕ) : decode B (List.replicate q z) = wordPower z.val q := by
    simp [decode, wordPower_replicate]
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [wordRep_cons, packetRead_cons, decode_append, wordRep_append, ih, rep_step]
    unfold packetWord
    rw [decode_append, hpow]
    simp

private noncomputable def choosePacket {β : Type u} (z : β) (R : ℕ) (v : List β) :
    List (PacketLabel β R z) :=
  open Classical in
  if h : ∃ w, (packetRead z w).IsRotated v then Classical.choose h else []

private theorem choosePacket_spec {β : Type u} (z : β) (R : ℕ) {v : List β}
    (h : ∃ w : List (PacketLabel β R z), (packetRead z w).IsRotated v) :
    (packetRead z (choosePacket z R v)).IsRotated v := by
  classical
  unfold choosePacket
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- Each level multiplies the number of cyclic canonical parsings by at most
its bound on the length of a codeword in the preceding units. -/
theorem cyclic_representatives (hT : T.Valid b) (u : List α) :
    ∃ V : List (List A), V.length ≤ (max 1 b) ^ T.depth ∧
      ∀ w : List A, (T.wordRep w).IsRotated u → ∃ v ∈ V, w.IsRotated v := by
  classical
  induction T with
  | letters =>
    exact ⟨[u], by simp [depth], fun w hw => ⟨u, by simp, rep_letters w ▸ hw⟩⟩
  | @step A T B hB z ih =>
    obtain ⟨hT, _, hLen, _, _⟩ := hT
    obtain ⟨V, hV, hCover⟩ := ih hT
    let n := max 1 b
    have hn : 0 < n := by dsimp [n]; omega
    have hb : ∀ w ∈ B, List.length w ≤ n := fun w hw => (hLen w hw).trans (le_max_right _ _)
    choose Y hY hYcover using fun v : List A => cyclic_decode_representatives hB hn hb v
    let Z := V.flatMap (fun v => (Y v).map (choosePacket z R))
    have hZ : Z.length ≤ n ^ (T.step B hB z).depth := by
      have h₁ : Z.length ≤ V.length * n := length_flatMap_le_mul V _ n (by
        intro v _
        simpa only [List.length_map] using hY v)
      rw [depth, pow_succ]
      exact h₁.trans (Nat.mul_le_mul_right _ hV)
    refine ⟨Z, hZ, ?_⟩
    intro w hw
    rw [step_wordRep_as_packetRead] at hw
    obtain ⟨v, hv, hrot⟩ := hCover _ hw
    obtain ⟨ps, hps, hps'⟩ := hYcover v (packetRead z w) hrot
    refine ⟨choosePacket z R ps, List.mem_flatMap.mpr ⟨v, hv, List.mem_map.mpr ⟨ps, hps, rfl⟩⟩, ?_⟩
    exact packetRead_rotated_injective z (hps'.trans (choosePacket_spec z R ⟨w, hps'⟩).symm)

def expansionBase (b R : ℕ) : ℕ := max 1 b * (R + 1)

private theorem expansionBase_pos (b R : ℕ) : 0 < expansionBase b R := by
  unfold expansionBase
  positivity

theorem labelRep_length_upper (hT : T.Valid b) (a : A) :
    (T.labelRep a).length ≤ (expansionBase b R) ^ T.depth := by
  induction T with
  | letters => simp [labelRep, depth]
  | @step A T B hB z ih =>
    obtain ⟨hT, _, hLen, _, _⟩ := hT
    have hl : (T.step B hB z).labelRep a = T.wordRep (decode B (packetWord z a)) := by
      rw [rep_step, packetWord, decode_append, wordPower_replicate]
      simp [decode]
    rw [hl]
    have h₁ := T.wordRep_length_upper_of_labels (ih hT) (decode B (packetWord z a))
    have h₂ := decode_length_upper (fun c hc => (hLen c hc).trans (le_max_right 1 b)) (packetWord z a)
    have h₃ : (decode B (packetWord z a)).length ≤ expansionBase b R := by
      have h₄ : (packetWord z a).length ≤ R + 1 := by
        simp [packetWord]
        have := a.1.isLt
        omega
      exact h₂.trans (by unfold expansionBase; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ h₄)
    rw [depth, pow_succ]
    exact h₁.trans ((Nat.mul_le_mul_right _ h₃).trans_eq (Nat.mul_comm ..))

theorem skippedReps_length (T : CountTower α R A) : T.skippedReps.length = T.depth := by
  induction T <;> simp [skippedReps, depth, *]

theorem skipped_length_upper (hT : T.Valid b) (w : List α) (hw : w ∈ T.skippedReps) :
    w.length ≤ (expansionBase b R) ^ T.depth := by
  induction T with
  | letters => simp [skippedReps] at hw
  | @step A T B hB z ih =>
    obtain ⟨hT, _, hLen, _, _⟩ := hT
    rw [skippedReps, List.mem_cons] at hw
    rw [depth, pow_succ]
    have hbase : 1 ≤ expansionBase b R := expansionBase_pos b R
    rcases hw with rfl | hw
    · have h₁ := T.wordRep_length_upper_of_labels (T.labelRep_length_upper hT) z.val
      have h₂ : z.val.length ≤ expansionBase b R := calc
        _ ≤ b := hLen _ z.property
        _ ≤ max 1 b := le_max_right _ _
        _ ≤ _ := by unfold expansionBase; simpa only [Nat.mul_one] using Nat.mul_le_mul_left (max 1 b) (Nat.succ_pos R)
      exact h₁.trans ((Nat.mul_le_mul_right _ h₂).trans_eq (Nat.mul_comm ..))
    · exact (ih hT hw).trans (by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left ((expansionBase b R) ^ T.depth) hbase)

end CountTower

end StarHeight
