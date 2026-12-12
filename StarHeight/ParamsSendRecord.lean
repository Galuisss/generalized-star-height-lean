module

public import StarHeight.DeepProgramRecord
public import StarHeight.EpisodeEarlyProgram
public import StarHeight.EpisodeOuterLocality

/-! Finite-window and translation laws for the record and its effective tuple. -/

@[expose] public section

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers
open scoped Classical

namespace StarHeight.EarlyPlan.Program

open EpisodeTuple EpisodeOuter

variable {α M W : Type*} [Monoid M] [Fintype M] [AddCommGroup W]
  {g K r d N : ℕ} (P : Program α W M g K r d N)

theorem layout_boundary_bounds (j : Fin (g+1)) : 0 ≤ P.layout.boundary j ∧ P.layout.boundary j ≤ P.I := by
  have h₀ := P.layout.sorted (Fin.zero_le j)
  rw [P.layout.start] at h₀
  exact ⟨h₀,P.layout.sorted (Fin.le_last j)⟩

theorem agrees_shift_iff {f v : ℤ → α} {s k a : ℤ} :
    AgreesOn (StreamShift.shift f a) (StreamShift.shift v a) (s+a) (k+a) ↔ AgreesOn f v s k := by
  refine ⟨?_,fun h => StreamShift.agrees h a⟩
  intro h i hi hi'
  simpa only [StreamShift.shift_add] using h (i+a) (by omega) (by omega)

theorem smallPeriodic_translate (f : ℤ → α) (d : ℕ) (s k a : ℤ) :
    SmallPeriodic d (StreamShift.shift f a) (s+a) (k+a) ↔ SmallPeriodic d f s k := by
  have hperiod (v : ℤ → α) (p : ℕ) (hp : Function.Periodic v (p:ℤ)) (z : ℤ) :
      Function.Periodic (StreamShift.shift v z) (p:ℤ) := by
    intro i
    unfold StreamShift.shift
    rw [show i+(p:ℤ)-z=i-z+p by ring,hp]
  constructor
  · rintro ⟨v,p,hp,hpd,hv,hq⟩
    refine ⟨StreamShift.shift v (-a),p,hp,hpd,hperiod v p hv (-a),?_⟩
    apply agrees_shift_iff.mp
    change AgreesOn (StreamShift.shift f a)
      (StreamShift.shift (StreamShift.shift v (-a)) a) (s+a) (k+a)
    have he : StreamShift.shift (StreamShift.shift v (-a)) a = v := by
      funext i
      simp [StreamShift.shift]
    rwa [he]
  · rintro ⟨v,p,hp,hpd,hv,hq⟩
    exact ⟨StreamShift.shift v a,p,hp,hpd,hperiod v p hv a,StreamShift.agrees hq a⟩

theorem tuple_translate (f : ℤ → α) (s a : ℤ) (mem : Memory M g K r) :
    P.tuple (StreamShift.shift f a) (s+a) mem = P.tuple f s mem := by
  have hp (x y : ℤ) :
      product P.T (StreamShift.shift f a) (s+a+x) (s+a+y) = product P.T f (s+x) (s+y) := by
    rw [add_right_comm s a x,add_right_comm s a y,StreamShift.product]
  have hq (x : ℤ) :
      product P.T (StreamShift.shift f a) (s+a) (s+a+x) = product P.T f s (s+x) := by
    simpa only [add_zero] using hp 0 x
  unfold tuple Record.effective
  cases mem with
  | none => simp only [hp]
  | some mem =>
    by_cases h : mem.slots.Nonempty
    · simp only [dite_eq_left h]
      funext i
      simp only [Record.valueAt,hp,hq]
    · simp only [dite_eq_right h,hp]

theorem tuple_congr {f f' : ℤ → α} {s k : ℤ} (mem : Memory M g K r)
    (hI : s+P.I ≤ k) (he : AgreesOn f f' s k) : P.tuple f s mem = P.tuple f' s mem := by
  have hp (i j : Fin (g+1)) :
      product P.T f (s+P.layout.boundary i) (s+P.layout.boundary j) =
      product P.T f' (s+P.layout.boundary i) (s+P.layout.boundary j) := by
    apply product_congr_in_bounds P.T he
    · have := (P.layout_boundary_bounds i).1
      omega
    · have := (P.layout_boundary_bounds j).2
      omega
  have hq (j : Fin (g+1)) :
      product P.T f s (s+P.layout.boundary j) = product P.T f' s (s+P.layout.boundary j) := by
    simpa only [P.layout.start,add_zero] using hp 0 j
  unfold tuple Record.effective
  cases mem with
  | none => simp only [hp]
  | some mem =>
    by_cases h : mem.slots.Nonempty
    · simp only [dite_eq_left h]
      funext i
      simp only [Record.valueAt,hp,hq]
    · simp only [dite_eq_right h,hp]

theorem deepRecord_translate (f v : ℤ → α) (s k a : ℤ) (mem : Memory M g K r) :
    P.deepRecord (StreamShift.shift f a) (StreamShift.shift v a) (s+a) (k+a) mem =
      P.deepRecord f v s k mem := by
  have hv : StreamShift.shift v a = Params.shiftStream v (-a) := by
    funext i
    simp [StreamShift.shift,Params.shiftStream,sub_eq_add_neg]
  have hslots : P.deepSlots (StreamShift.shift f a) (StreamShift.shift v a) (s+a) (k+a) =
      P.deepSlots f v s k := by
    unfold deepSlots
    have hPeriod := Params.shortPeriod_shiftStream (d := d) v (-a)
    rw [← hv] at hPeriod
    rw [propext hPeriod]
    split
    · ext i
      rw [Set.mem_ofPred_eq,Set.mem_ofPred_eq,add_right_comm s a,agrees_shift_iff]
    · rfl
  have hBound (p q : ℤ) :
      product P.T (StreamShift.shift f a) (s+a+p) (s+a+q) = product P.T f (s+p) (s+q) := by
    rw [add_right_comm s a p,add_right_comm s a q,StreamShift.product]
  have hPast (p : ℤ) :
      product P.T (StreamShift.shift f a) (s+a+p) (k+a) = product P.T f (s+p) k := by
    rw [add_right_comm s a p,StreamShift.product]
  unfold deepRecord
  rw [hslots,smallPeriodic_translate]
  cases mem with
  | none => simp only [Record.advance,Record.atBoundary,hBound,hPast]
  | some mem => simp only [Record.advance,StreamShift.product]

theorem deepRecord_congr {f f' v : ℤ → α} {s k : ℤ} (mem : Memory M g K r)
    (hI : s+P.I ≤ k) (he : AgreesOn f f' s k) :
    P.deepRecord f v s k mem = P.deepRecord f' v s k mem := by
  have hslots : P.deepSlots f v s k = P.deepSlots f' v s k := by
    unfold deepSlots
    split
    · ext i
      have hLow := P.layout_pos_nonneg i
      change AgreesOn f v (s+P.layout.position i) k ↔ AgreesOn f' v (s+P.layout.position i) k
      exact ⟨fun h x hx h' => (he x (by omega) h').symm.trans (h x hx h'),
        fun h x hx h' => (he x (by omega) h').trans (h x hx h')⟩
    · rfl
  have hPure : SmallPeriodic d f s k ↔ SmallPeriodic d f' s k := by
    refine ⟨?_,?_⟩
    · rintro ⟨u,p,hp,hpd,hper,h⟩
      exact ⟨u,p,hp,hpd,hper,fun x hx hx' => (he x hx hx').symm.trans (h x hx hx')⟩
    · rintro ⟨u,p,hp,hpd,hper,h⟩
      exact ⟨u,p,hp,hpd,hper,fun x hx hx' => (he x hx hx').trans (h x hx hx')⟩
  have hWhole := product_congr_in_bounds P.T he (le_refl s) (le_refl k)
  have hPast (i : Fin (g+1)) :
      product P.T f (s+P.layout.boundary i) k = product P.T f' (s+P.layout.boundary i) k := by
    apply product_congr_in_bounds P.T he _ le_rfl
    have := (P.layout_boundary_bounds i).1
    omega
  have hBound (i j : Fin (g+1)) :
      product P.T f (s+P.layout.boundary i) (s+P.layout.boundary j) =
      product P.T f' (s+P.layout.boundary i) (s+P.layout.boundary j) := by
    apply product_congr_in_bounds P.T he
    · have := (P.layout_boundary_bounds i).1
      omega
    · have := (P.layout_boundary_bounds j).2
      omega
  unfold deepRecord
  rw [hslots,hPure]
  cases mem with
  | none => simp only [Record.advance,Record.atBoundary,hBound,hPast]
  | some r => simp only [Record.advance,hWhole]

theorem nextSlots_translate (f v : ℤ → α) (b a : ℤ) :
    P.nextSlots (StreamShift.shift f a) (StreamShift.shift v a) (b+a) = P.nextSlots f v b := by
  ext i
  unfold nextSlots
  rw [Set.mem_ofPred_eq,Set.mem_ofPred_eq,add_right_comm b a,agrees_shift_iff]

theorem nextSlots_congr {f f' v : ℤ → α} {b k e : ℤ} (hb : k ≤ b) (hi : b+P.I ≤ e)
    (he : AgreesOn f f' k e) : P.nextSlots f v b = P.nextSlots f' v b := by
  ext i
  have h₀ := P.layout_pos_le i
  exact ⟨fun h x hx hx' => (he x (by omega) (by omega)).symm.trans (h x hx hx'),
    fun h x hx hx' => (he x (by omega) (by omega)).trans (h x hx hx')⟩

end StarHeight.EarlyPlan.Program
