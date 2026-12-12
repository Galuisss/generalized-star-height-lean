module

public import StarHeight.GroupLengthRotations

@[expose] public section

namespace StarHeight.CountTower
open List
open scoped Computability

variable {β : Type*} {R : ℕ}

/-- The canonical run followed by its non-skipped codeword, in codeword units. -/
abbrev PacketLabel (β : Type*) (R : ℕ) (z : β) := Fin (R + 1) × {b : β // b ≠ z}

def packetWord (z : β) (a : PacketLabel β R z) : List β := List.replicate a.1.val z ++ [a.2.val]

def packetRead (z : β) (w : List (PacketLabel β R z)) : List β := w.flatMap (packetWord z)

@[simp] theorem packetRead_nil (z : β) : packetRead (R := R) z [] = [] := rfl

@[simp] theorem packetRead_cons (z : β) (a : PacketLabel β R z) (w : List (PacketLabel β R z)) :
    packetRead z (a :: w) = packetWord z a ++ packetRead z w := rfl

@[simp] theorem packetRead_append (z : β) (u v : List (PacketLabel β R z)) :
    packetRead z (u ++ v) = packetRead z u ++ packetRead z v := by simp [packetRead]

private theorem packetWord_prefix {z : β} {a b : PacketLabel β R z}
    (h : packetWord z a <+: packetWord z b) : a = b := by
  have hl : a.1.val ≤ b.1.val := by simpa [packetWord] using h.length_le
  have hi : a.1.val < (packetWord z a).length := by simp [packetWord]
  have he := List.prefix_iff_getElem?.mp h a.1.val hi
  have ha : (packetWord z a)[a.1.val] = a.2.val := by simp [packetWord]
  by_cases hlt : a.1.val < b.1.val
  · rw [ha, packetWord, List.getElem?_append_left (by simpa using hlt),
      List.getElem?_eq_getElem (by simpa using hlt), List.getElem_replicate] at he
    exact (a.2.property (Option.some.inj he).symm).elim
  · have hab : a.1.val = b.1.val := by omega
    have hb : (packetWord z b)[a.1.val]? = some b.2.val := by rw [hab]; simp [packetWord]
    rw [ha, hb] at he
    exact Prod.ext (Fin.ext hab) (Subtype.ext (Option.some.inj he).symm)

private def packetCode (z : β) (R : ℕ) : Language β := Set.range (packetWord (R := R) z)

private theorem packetCode_prefix (z : β) : IsPrefixCode (packetCode z R) := by
  constructor
  · rintro ⟨a, ha⟩
    have hh := congrArg List.length ha
    simp [packetWord] at hh
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ h
    exact congrArg (packetWord z) (packetWord_prefix h)

private theorem packetRead_injective (z : β) : Function.Injective (packetRead (R := R) z) := by
  let f (a : PacketLabel β R z) : Codeword (packetCode z R) := ⟨packetWord z a, ⟨a, rfl⟩⟩
  have hf : Function.Injective f := by
    intro a b h
    have he : packetWord z a = packetWord z b := congrArg Subtype.val h
    exact packetWord_prefix (he ▸ List.prefix_rfl)
  have he (w : List (PacketLabel β R z)) :
    decode (packetCode z R) (w.map f) = packetRead z w := by
    induction w <;> simp [*, f]
  intro u v h
  apply List.map_injective_iff.mpr hf
  apply (packetCode_prefix z).decode_injective
  rw [he, he, h]

private theorem packetRead_ne_nil (z : β) {w : List (PacketLabel β R z)} (hw : w ≠ []) :
    packetRead z w ≠ [] := by
  intro he
  exact hw (packetRead_injective z he)

private theorem packetRead_last (z : β) {w : List (PacketLabel β R z)} (hw : w ≠ []) :
    ∃ b ≠ z, (packetRead z w).getLast? = some b := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    by_cases hw' : w = []
    · subst w
      exact ⟨a.2.val, a.2.property, by simp [packetWord]⟩
    · obtain ⟨b, hb, he⟩ := ih hw'
      exact ⟨b, hb, by simpa only [packetRead_cons, getLast?_append_of_ne_nil _ (packetRead_ne_nil z hw')] using he⟩

private theorem packetRead_end_prefix (z : β) {a : List β} {b : β} (hb : b ≠ z)
    (ha : a.getLast? = some b) {w : List (PacketLabel β R z)}
    (hw : a <+: packetRead z w) :
    ∃ u v : List (PacketLabel β R z), w = u ++ v ∧ a = packetRead z u := by
  induction w generalizing a with
  | nil =>
    have he : a = [] := prefix_nil.mp hw
    simp [he] at ha
  | cons c w ih =>
    rw [packetRead_cons] at hw
    by_cases hlen : a.length < (packetWord z c).length
    · have hle : a.length ≤ (List.replicate c.1.val z).length := by
        simp [packetWord] at hlen ⊢
        omega
      have hpre : a <+: List.replicate c.1.val z :=
        List.prefix_of_prefix_length_le hw
          ((List.prefix_append _ _).trans (List.prefix_append (packetWord z c) _)) hle
      have hmem : b ∈ a := List.mem_of_getLast? ha
      have := List.mem_replicate.mp (hpre.subset hmem)
      exact (hb this.2).elim
    · have hp : packetWord z c <+: a :=
        List.prefix_of_prefix_length_le (List.prefix_append _ _) hw (Nat.le_of_not_lt hlen)
      obtain ⟨tail, rfl⟩ := hp
      by_cases he : tail = []
      · subst tail
        exact ⟨[c], w, rfl, by simp⟩
      · have hp' : tail <+: packetRead z w := by
          obtain ⟨rest, hr⟩ := hw
          exact ⟨rest, List.append_cancel_left (by simpa only [append_assoc] using hr)⟩
        rw [List.getLast?_append_of_ne_nil _ he] at ha
        obtain ⟨u, v, he, hu⟩ := ih ha hp'
        exact ⟨c :: u, v, congrArg (List.cons c) he, by rw [packetRead_cons, hu]⟩

/-- A cyclic decomposition into runs and their following non-skipped words is unique,
up to rotation of the resulting labels. -/
theorem packetRead_rotated_injective (z : β) {u v : List (PacketLabel β R z)}
    (h : (packetRead z u).IsRotated (packetRead z v)) : u.IsRotated v := by
  obtain ⟨k, hk, hrot⟩ := isRotated_iff_mod.mp h
  by_cases hzero : k = 0
  · rw [hzero, rotate_zero] at hrot
    rw [packetRead_injective z hrot]
  have hv : v ≠ [] := by
    intro he
    subst v
    rw [packetRead_nil, List.rotate_eq_nil_iff] at hrot
    rw [hrot] at hk
    exact hzero (by simp at hk; omega)
  obtain ⟨b, hb, hlast⟩ := packetRead_last z hv
  let a := (packetRead z u).take k
  let c := (packetRead z u).drop k
  have hac : a ++ c = packetRead z u := List.take_append_drop _ _
  have hca : c ++ a = packetRead z v := (List.rotate_eq_drop_append_take hk).symm.trans hrot
  have ha : a ≠ [] := by
    have he : a.length = k := by simp [a, Nat.min_eq_left hk]
    intro he'
    simp [he'] at he
    exact hzero he.symm
  have hlast' : a.getLast? = some b := by rw [← hca, getLast?_append_of_ne_nil _ ha] at hlast; exact hlast
  obtain ⟨s, t, hu, hs⟩ := packetRead_end_prefix z hb hlast' (List.take_prefix _ _)
  have ht : c = packetRead z t := by
    rw [hs, hu, packetRead_append] at hac
    exact List.append_cancel_left hac
  have hv' : packetRead z (t ++ s) = packetRead z v := by rw [packetRead_append, ← ht, ← hs, hca]
  rw [hu, ← packetRead_injective z hv']
  exact isRotated_append

end StarHeight.CountTower
