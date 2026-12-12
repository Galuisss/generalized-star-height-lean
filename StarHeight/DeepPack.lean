module

public import StarHeight.Delivery

@[expose] public section

namespace StarHeight.EarlyPlan.Message

open StarHeight.DeepHead EarlyState

variable {M X : Type*} {g K r h : ℕ}

/-- Place the signed displacement and the endpoint residue of a sending
head in their finite message fields. -/
def pack (b : BaseData) (hShift : |b.roundShift| ≤ h)
    (hResidue : 0 ≤ b.roundResidue ∧ b.roundResidue < (2 : ℕ)^r)
    (middle : Bool) (phaseClass : Fin (2^r)) (bits : Bool × Bool) (head : X) (state : Space M)
    (effective : M) (mem : Memory M g K r) : Message M X g K r h where
  row := b.row
  middle := middle
  displacement := ⟨(b.roundShift + h).toNat, by
    have he := abs_le.mp hShift
    exact (Int.toNat_lt (by omega)).mpr (by push_cast; omega)⟩
  marker := ⟨b.roundResidue.toNat,by
    exact (Int.toNat_lt hResidue.1).mpr hResidue.2⟩
  phaseClass := phaseClass
  standard := bits.1
  wrapped := bits.2
  head := head
  state := state
  effective := effective
  record := mem

@[simp] theorem pack_delta (b : BaseData) (hShift : |b.roundShift| ≤ h)
    (hResidue : 0 ≤ b.roundResidue ∧ b.roundResidue < (2 : ℕ)^r)
    (middle : Bool) (phaseClass : Fin (2^r)) (bits : Bool × Bool) (head : X) (state : Space M) (m : M)
    (mem : Memory M g K r) : (pack b hShift hResidue middle phaseClass bits head state m mem).delta = b.roundShift := by
  have hLo := (abs_le.mp hShift).1
  simp only [delta,pack,Int.toNat_of_nonneg (show 0 ≤ b.roundShift + h by omega),add_sub_cancel_right]

@[simp] theorem pack_marker (b : BaseData) (hShift : |b.roundShift| ≤ h)
    (hResidue : 0 ≤ b.roundResidue ∧ b.roundResidue < (2 : ℕ)^r)
    (middle : Bool) (phaseClass : Fin (2^r)) (bits : Bool × Bool) (head : X) (state : Space M) (m : M)
    (mem : Memory M g K r) :
    ((pack b hShift hResidue middle phaseClass bits head state m mem).marker.val : ℤ) = b.roundResidue := by
  exact Int.toNat_of_nonneg hResidue.1

end StarHeight.EarlyPlan.Message

namespace StarHeight.DeepHead

open EpisodeTerminal

variable {α V : Type*} [AddCommGroup V]

theorem data_correction (A : Parameters α V) (f v : ℤ → α) (s : ℤ) (act : Option ℤ) :
    let b := data A f v s act
    (if b.row = .unmarked then b.roundShift else 0) = b.clockCorrection := by
  cases act with
  | none => simp [data_plain]
  | some h =>
    cases hm : A.η f h with
    | none => simp [data_unmarked A hm]
    | some m => simp [data_marked A hm]


theorem data_shift_bound (A : Parameters α V) (f v : ℤ → α) (s : ℤ)
    {act : Option ℤ} {H : ℤ} (hH : 0 ≤ H)
    (hBound : ∀ t, act = some t → |t-s| ≤ H) :
    |(data A f v s act).roundShift| ≤ H := by
  cases act with
  | none => simpa only [data_plain,abs_zero] using hH
  | some t =>
    have ht := hBound t rfl
    cases hm : A.η f t with
    | none => simpa only [data_unmarked A hm] using ht
    | some m => simpa only [data_marked A hm] using ht

theorem data_residue_range (A : Parameters α V) (f v : ℤ → α) (s : ℤ) (act : Option ℤ)
    (hM : 0 < A.scale.modulus) :
    0 ≤ (data A f v s act).roundResidue ∧ (data A f v s act).roundResidue < A.scale.modulus := by
  cases act with
  | none => exact ⟨le_rfl,hM⟩
  | some t =>
    cases hm : A.η f t with
    | none => simpa only [data_unmarked A hm] using And.intro (le_rfl : (0:ℤ) ≤ 0) hM
    | some m =>
      simp only [data_marked A hm]
      exact ⟨Int.emod_nonneg _ hM.ne',Int.emod_lt_of_pos _ hM⟩

end StarHeight.DeepHead

namespace StarHeight.EarlyPlan.Program

open StarHeight.DeepHead EarlyState

variable {α W M X : Type*} [AddCommGroup W] [Monoid M] [Fintype M]
variable {g K r d N h : ℕ} (P : Program α W M g K r d N)
variable (B : Mail α W M X g K r d N h P)

noncomputable def packetFor (f v : ℤ → α) (s k : ℤ) (middle : Bool) (phaseClass : Fin (2^r))
    (a : Space M × Memory M g K r)
    (hShift : |(data P.E f v s (P.contactOrigin f s)).roundShift| ≤ h)
    (hResidue : 0 ≤ (data P.E f v s (P.contactOrigin f s)).roundResidue ∧
      (data P.E f v s (P.contactOrigin f s)).roundResidue < (2 : ℕ)^r) :
    Message M X g K r h :=
  Message.pack (data P.E f v s (P.contactOrigin f s)) hShift hResidue
    middle phaseClass (B.bit f v s) (B.encode f v s k) (P.sendState B.front f v s a.1 a.2)
      (P.through f v s a.2) (P.deepRecord f v s k a.2)

theorem packet_dispatch (f v : ℤ → α) (s k : ℤ) (middle : Bool) (phaseClass : Fin (2^r))
    (a : Space M × Memory M g K r)
    (hShift : |(data P.E f v s (P.contactOrigin f s)).roundShift| ≤ h)
    (hResidue : 0 ≤ (data P.E f v s (P.contactOrigin f s)).roundResidue ∧
      (data P.E f v s (P.contactOrigin f s)).roundResidue < (2 : ℕ)^r) :
    P.dispatch B (P.packetFor B f v s k middle phaseClass a hShift hResidue) f v s k a :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem dispatch_at_copy {m : Message M X g K r h} {f v : ℤ → α} {s k k' : ℤ}
    {a : Space M × Memory M g K r}
    (hd : P.dispatch B m f v s k a)
    (hHead : B.encode f v s k = B.encode f v s k')
    (hRecord : P.deepRecord f v s k a.2 = P.deepRecord f v s k' a.2) :
    P.dispatch B m f v s k' a :=
  ⟨hd.1,hd.2.1,hd.2.2.1.trans hRecord,hd.2.2.2.1.trans hHead,hd.2.2.2.2⟩

end StarHeight.EarlyPlan.Program
