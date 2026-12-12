module

public import StarHeight.CountsSingle
public import StarHeight.CountsWords

/-! The packets used to count occurrences of an imprimitive codeword. -/

@[expose] public section

open scoped Computability
open List OAI.GeneralizedStarHeight.PeriodicTemplates

namespace StarHeight

variable {A α : Type*}

/-- A packet is either a full run of the skipped label or a short run ending in
another label. -/
abbrev Packet (a : A) (m : ℕ) := Unit ⊕ (Fin m × {b : A // b ≠ a})

def packetLabels (a : A) (m : ℕ) : Packet a m → List A
  | .inl _ => List.replicate m a
  | .inr (i, b) => List.replicate i.val a ++ [b.val]

private theorem getElem?_replicate (a : A) (r i : ℕ) :
    (List.replicate r a)[i]? = if i < r then some a else none := by
  by_cases h : i < r
  · rw [List.getElem?_eq_getElem (by simpa using h), List.getElem_replicate, ite_eq_left h]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h), ite_eq_right h]

private theorem lastOfPacket (a b : A) (i : ℕ) :
    (List.replicate i a ++ [b])[i]? = some b := by
  simpa only [List.length_replicate] using
    (List.getElem?_concat_length (l := List.replicate i a) (a := b))

private theorem packetLabels_inl_not_prefix_run (a : A) {m r : ℕ} (hr : r < m) (p : Packet a m) :
    ¬ packetLabels a m p <+: List.replicate r a := by
  intro hp
  cases p with
  | inl e =>
    have := hp.length_le
    simp [packetLabels] at this
    omega
  | inr p =>
    obtain ⟨i, b⟩ := p
    have hl : i.val < r := by
      have := hp.length_le
      simp [packetLabels] at this
      omega
    have he := List.prefix_iff_getElem?.mp hp i.val (by simp [packetLabels])
    simp only [packetLabels, List.getElem_concat_length, List.length_replicate,
      getElem?_replicate, ite_eq_left hl, Option.some_inj] at he
    exact b.property he.symm

theorem packetLabels_prefix_eq (a : A) (m : ℕ) {p q : Packet a m}
    (h : packetLabels a m p <+: packetLabels a m q) : p = q := by
  cases p with
  | inl p =>
    cases q with
    | inl q => simp
    | inr q =>
      obtain ⟨j, b⟩ := q
      have he := List.prefix_iff_getElem?.mp h j.val (by simp [packetLabels])
      simp only [packetLabels, lastOfPacket, List.getElem_replicate, Option.some_inj] at he
      exact (b.property he).elim
  | inr p =>
    cases q with
    | inl q =>
      obtain ⟨i, b⟩ := p
      have he := List.prefix_iff_getElem?.mp h i.val (by simp [packetLabels])
      have eq : a = b.val := by
        simpa only [packetLabels, getElem?_replicate, ite_eq_left i.isLt,
          List.getElem_concat_length, List.length_replicate, Option.some_inj] using he
      exact (b.property eq.symm).elim
    | inr q =>
      obtain ⟨i, b⟩ := p
      obtain ⟨j, c⟩ := q
      have hij : i.val ≤ j.val := by
        have := h.length_le
        simp only [packetLabels, List.length_append, List.length_replicate,
          List.length_cons, List.length_nil, Nat.add_le_add_iff_right] at this
        exact this
      have he := List.prefix_iff_getElem?.mp h i.val (by simp [packetLabels])
      by_cases hlt : i.val < j.val
      · rw [packetLabels, List.getElem?_append_left (by simpa using hlt), getElem?_replicate,
          ite_eq_left hlt] at he
        have eb : a = b.val := by simpa [packetLabels] using he
        exact (b.property eb.symm).elim
      · have eij : i = j := Fin.ext (by omega)
        subst j
        have e : c.val = b.val := by
          simpa only [packetLabels, lastOfPacket, List.length_replicate,
            List.getElem_concat_length, Option.some_inj] using he
        exact congrArg (fun t => Sum.inr (i, t)) (Subtype.ext e.symm)

theorem packetLabels_nonempty (a : A) {m : ℕ} (hm : 0 < m) (p : Packet a m) :
    packetLabels a m p ≠ [] := by
  cases p with
  | inl p =>
    intro h
    have e := congrArg List.length h
    simp [packetLabels, Nat.ne_of_gt hm] at e
  | inr p => simp [packetLabels]

theorem packetLabels_injective (a : A) (m : ℕ) :
    Function.Injective (packetLabels a m) :=
  fun _ _ h => packetLabels_prefix_eq a m (h ▸ List.prefix_rfl)

theorem packetLabelSet_prefix (a : A) {m : ℕ} (hm : 0 < m) :
    IsPrefixCode (Set.range (packetLabels a m) : Language A) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p, e⟩
    exact packetLabels_nonempty a hm p e
  · rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩ h
    exact congrArg (packetLabels a m) (packetLabels_prefix_eq a m h)

private theorem initialRun (a : A) (w : List A) :
    (∃ n, w = List.replicate n a) ∨
      ∃ n b u, b ≠ a ∧ w = List.replicate n a ++ b :: u := by
  induction w with
  | nil => exact Or.inl ⟨0, rfl⟩
  | cons b w ih =>
    by_cases h : b = a
    · subst b
      obtain ⟨n, e⟩ | ⟨n, b, u, hb, e⟩ := ih
      · exact Or.inl ⟨n + 1, congrArg (a :: ·) e⟩
      · exact Or.inr ⟨n + 1, b, u, hb, congrArg (a :: ·) e⟩
    · exact Or.inr ⟨0, b, w, h, rfl⟩

/-- Packetization covers every word after separating a short final run. -/
theorem exists_packetization (a : A) {m : ℕ} (hm : 0 < m) (w : List A) :
    ∃ ps : List (Packet a m), ∃ r : Fin m,
      w = ps.flatMap (packetLabels a m) ++ List.replicate r.val a := by
  have H (k : ℕ) :
      (List.replicate k (Sum.inl () : Packet a m)).flatMap (packetLabels a m) =
        List.replicate (m * k) a := by
    rw [List.flatMap_replicate]
    simp [packetLabels, Nat.mul_comm]
  obtain ⟨n, hw⟩ | ⟨n, b, u, hne, hw⟩ := initialRun a w
  · refine ⟨List.replicate (n / m) (.inl ()), ⟨n % m, Nat.mod_lt _ hm⟩, ?_⟩
    rw [hw, H, List.replicate_append_replicate, Nat.add_comm, Nat.mod_add_div]
  · obtain ⟨ps, r, hu⟩ := exists_packetization a hm u
    refine ⟨List.replicate (n / m) (.inl ()) ++
      .inr (⟨n % m, Nat.mod_lt _ hm⟩, ⟨b, hne⟩) :: ps, r, ?_⟩
    rw [hw]
    simp only [List.flatMap_append, List.flatMap_cons, H, packetLabels]
    have hrep : List.replicate (m * (n / m)) a ++ List.replicate (n % m) a =
        List.replicate n a := by rw [List.replicate_append_replicate, Nat.add_comm, Nat.mod_add_div]
    rw [hu]
    change List.replicate n a ++ ([b] ++ (ps.flatMap (packetLabels a m) ++ List.replicate r.val a)) =
      _
    simp only [← List.append_assoc, hrep]
termination_by w.length
decreasing_by
  have he := congrArg List.length hw
  simp [List.length_append] at he
  omega

/-- Both the packet sequence and the remainder length are uniquely determined. -/
theorem packetization_injective (a : A) {m : ℕ} :
    Function.Injective (fun p : List (Packet a m) × Fin m =>
      p.1.flatMap (packetLabels a m) ++ List.replicate p.2.val a) := by
  intro ⟨p, i⟩ ⟨q, j⟩ h
  simp only at h
  induction p generalizing q with
  | nil =>
    cases q with
    | nil =>
      have he := congrArg List.length h
      simp only [List.flatMap_nil, List.nil_append, List.length_replicate] at he
      exact congrArg (fun t => (([] : List (Packet a m)), t)) (Fin.ext he)
    | cons b q =>
      simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons, List.append_assoc] at h
      exact (packetLabels_inl_not_prefix_run a i.isLt b ⟨_, h.symm⟩).elim
  | cons a₁ p ih =>
    cases q with
    | nil =>
      simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons, List.append_assoc] at h
      exact (packetLabels_inl_not_prefix_run a j.isLt a₁ ⟨_, h⟩).elim
    | cons a₂ q =>
      simp only [List.flatMap_cons, List.append_assoc] at h
      have hp : packetLabels a m a₁ <+: packetLabels a m a₁ ++
          (p.flatMap (packetLabels a m) ++ List.replicate i.val a) := List.prefix_append _ _
      have hq : packetLabels a m a₂ <+: packetLabels a m a₁ ++
          (p.flatMap (packetLabels a m) ++ List.replicate i.val a) := ⟨_, h.symm⟩
      have e : a₁ = a₂ := (List.prefix_or_prefix_of_prefix hp hq).elim
        (packetLabels_prefix_eq a m) (fun h => (packetLabels_prefix_eq a m h).symm)
      subst a₂
      exact congrArg (fun yz : List (Packet a m) × Fin m => (a₁ :: yz.1, yz.2))
        (ih q (List.append_cancel_left h))

variable {P : Language α}

private theorem IsPrefixCode.decode_prefix {v w : List (Codeword P)} (hP : IsPrefixCode P)
    (h : decode P v <+: decode P w) : v <+: w := by
  have hf := OAI.GeneralizedStarHeight.EpisodeAlgebra.flatten_prefix hP.toOAI
    (es := v.map Subtype.val) (fs := w.map Subtype.val) ?_ ?_ h
  · apply List.prefix_iff_getElem.mpr
    refine ⟨by simpa using hf.length_le, ?_⟩
    intro i hi
    apply Subtype.ext
    have he := List.IsPrefix.getElem hf (i := i) (by simpa using hi)
    simpa only [List.getElem_map] using he
  · simp only [OAI.GeneralizedStarHeight.EpisodeAlgebra.AllIn, List.mem_map]
    rintro _ ⟨u, _, rfl⟩
    exact u.property
  · simp only [OAI.GeneralizedStarHeight.EpisodeAlgebra.AllIn, List.mem_map]
    rintro _ ⟨u, _, rfl⟩
    exact u.property

/-- The physical prefix code associated to the packets of an existing prefix code. -/
def packetCode (P : Language α) (a : Codeword P) (m : ℕ) : Language α :=
  Set.range (fun p : Packet a m => decode P (packetLabels a m p))

theorem packetCode_prefix (hP : IsPrefixCode P) (a : Codeword P) {m : ℕ} (hm : 0 < m) :
    IsPrefixCode (packetCode P a m) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p, e⟩
    exact packetLabels_nonempty a hm p (hP.decode_injective (e.trans (decode_nil P).symm))
  · rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩ hl
    rw [packetLabels_prefix_eq a m (hP.decode_prefix hl)]

theorem packetCode_finite (hfin : Set.Finite (P : Set (List α))) (a : Codeword P) (m : ℕ) :
    Set.Finite (packetCode P a m : Set (List α)) := by
  have : Finite (Codeword P) := hfin.to_subtype
  exact Set.finite_range _

end StarHeight
