module

public import StarHeight.DeepBoundary
public import StarHeight.Transmission

/-! A record is computed on the canonical parsing, independently of the input
vector and the factorization used to read the word. The shift may consult all
these records, including the one at the source of a delayed correction. -/

@[expose] public section
namespace StarHeight

open OAI.GeneralizedStarHeight EpisodeAlgebra WordIntervals
open EpisodeTerminal EpisodeTerminal.Parameters DeepStop DeepTracking
open scoped Classical Computability

variable {α V U R J : Type*} [AddCommGroup V] [AddCommGroup U]

structure Run (α V U R : Type*) [AddCommGroup V] [AddCommGroup U] where
  terminal : Parameters α V
  bounds : terminal.Bounds
  long : 11 * terminal.scale.width < terminal.scale.restartLength
  initial : R
  advance : (ℤ → α) → ℤ → R → R
  act : List α → U →+ U
  delta : (ℤ → α) → ℤ → (ℤ → R) → ℤ → U

namespace Run
variable (B : Run α V U R) (f : ℤ → α) (e : ℤ)

noncomputable def next (s : ℤ) := (B.terminal.evaluate f s).ending

def Reach (s : ℤ) := Boundaries B.terminal f 0 s

theorem positive (s : ℤ) : s < B.next f s := by
  have := (B.terminal.length_bounds B.bounds f s).1
  have := B.long
  unfold next
  omega

noncomputable def along {X : Type*} (x : X) (step : ℤ → X → X) (s : ℤ) : X :=
  let b := boundaryAt B.terminal f 0
  let path : ℕ → X := Nat.rec x (fun i z => step (b i) z)
  if h : ∃ n, b n = s then path h.choose else x

theorem along_at {X : Type*} (x : X) (step : ℤ → X → X) (i : ℕ) :
    B.along f x step (boundaryAt B.terminal f 0 i) =
      Nat.rec x (fun j z => step (boundaryAt B.terminal f 0 j) z) i := by
  have he : ∃ n, boundaryAt B.terminal f 0 n = boundaryAt B.terminal f 0 i := ⟨i,rfl⟩
  have hm : StrictMono (boundaryAt B.terminal f 0) := boundaryAt_increasing B.bounds B.long
  simp only [along,dite_eq_left he,hm.injective he.choose_spec]

theorem along_start {X : Type*} (x : X) (step : ℤ → X → X) : B.along f x step 0 = x :=
  B.along_at f x step 0

theorem along_step {X : Type*} (x : X) (step : ℤ → X → X) {s : ℤ} (hs : B.Reach f s) :
    B.along f x step (B.next f s) = step s (B.along f x step s) := by
  obtain ⟨n,rfl,_⟩ := Boundaries.index hs
  rw [show B.next f (boundaryAt B.terminal f 0 n) = boundaryAt B.terminal f 0 (n+1) from rfl,
    B.along_at,B.along_at]

noncomputable def record := B.along f B.initial (B.advance f)

noncomputable def state (x : U) := B.along f x fun s y =>
  B.act (piece f s (B.next f s)) y + B.delta f e (B.record f) s

@[simp] theorem record_start : B.record f 0 = B.initial := B.along_start f _ _

@[simp] theorem state_start (x : U) : B.state f e x 0 = x := B.along_start f _ _

theorem record_step {s : ℤ} (hs : B.Reach f s) :
    B.record f (B.next f s) = B.advance f s (B.record f s) := B.along_step f _ _ hs

theorem state_step (x : U) {s : ℤ} (hs : B.Reach f s) :
    B.state f e x (B.next f s) =
      B.act (piece f s (B.next f s)) (B.state f e x s) + B.delta f e (B.record f) s :=
  B.along_step f _ _ hs

def Parses (D : Language α) : Prop :=
  ∀ w ∈ D, ∀ f s, Realizes w s f → B.next f s = s+w.length ∧ SkippedAt B.terminal f s

def step (w : List α) (x : U) : U := B.act w x

theorem parsed {D : Language α} (hD : B.Parses D) {es : List (List α)}
    (h : AllIn D es) {s : ℤ} (hr : Realizes es.flatten s f) (hs : B.Reach f s)
    (x : U) :
    B.Reach f (s+es.flatten.length) ∧
    B.state f e x (s+es.flatten.length) =
      updateWord B.step (B.state f e x s - B.state f e 0 s) es + B.state f e 0 (s+es.flatten.length) := by
  induction es generalizing s with
  | nil => simp [updateWord,hs]
  | cons w es ih =>
    rw [List.flatten_cons] at hr
    obtain ⟨he,hsk⟩ := hD w (h w (by simp)) f s hr.append_left
    have hn : B.Reach f (s+w.length) := Boundaries.advance hs hsk he (he ▸ B.positive f s)
    have hp := ih (fun u hu => h u (by simp [hu])) hr.append_right hn
    have hstep (y : U) : B.state f e y (s+w.length) = B.act w (B.state f e y s) +
        B.delta f e (B.record f) s := by
      have hh := B.state_step f e y hs
      rwa [he,realizes_piece hr.append_left] at hh
    simp only [List.flatten_cons,List.length_append,Nat.cast_add,← add_assoc,
      updateWord_cons]
    rw [hstep x,hstep 0,add_sub_add_right_eq_sub,← map_sub] at hp
    exact hp

noncomputable def shift [Nonempty α] (w : List α) := B.state (streamOf w) w.length 0 w.length

theorem output [Nonempty α] {D : Language α} (hD : B.Parses D) {es : List (List α)}
    (h : AllIn D es) (x : U) :
    B.Reach (streamOf es.flatten) es.flatten.length ∧
    B.state (streamOf es.flatten) es.flatten.length x es.flatten.length =
      updateWord B.step x es + B.shift es.flatten := by
  simpa only [zero_add,state_start,sub_zero,shift] using
    B.parsed _ es.flatten.length hD h (streamOf_realizes es.flatten) .start x

end Run
end StarHeight
