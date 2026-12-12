module

public import StarHeight.Run

/-! Delayed translations. A source is a boundary of the canonical parsing.
Only the proof of a successful path uses the absence of pending terms. -/

@[expose] public section
namespace StarHeight

open EpisodeTerminal DeepTracking
open scoped Classical

variable {α V U R : Type*} [AddCommGroup V] [AddCommGroup U]
  {B : Run α V U R} {f : ℤ → α} {s t u : ℤ}

theorem Run.reachable_nonneg (h : B.Reach f s) : 0 ≤ s := by
  obtain ⟨n,rfl,_⟩ := Boundaries.index h
  exact (boundaryAt_increasing B.bounds B.long (f := f) (s := 0)).monotone (Nat.zero_le n)

theorem Run.next_le (h : B.Reach f s) (h' : B.Reach f t) (he : s < t) : B.next f s ≤ t := by
  obtain ⟨n,rfl,_⟩ := Boundaries.index h
  obtain ⟨m,rfl,_⟩ := Boundaries.index h'
  have hm : StrictMono (boundaryAt B.terminal f 0) := boundaryAt_increasing B.bounds B.long
  exact hm.monotone (Nat.succ_le_of_lt (hm.lt_iff_lt.mp he))

namespace Delayed
variable (A : Parameters α V) (f : ℤ → α) (post : ℤ → ℤ → U)

noncomputable def before (t : ℤ) :=
  (Finset.Ico 0 t).filter (fun s => Boundaries A f 0 s)

noncomputable def sum (t : ℤ) := ∑ s ∈ before A f t, post s t

def Clear (s : ℤ) : Prop :=
  ∀ z, Boundaries A f 0 z → z < s → ∀ t, s ≤ t → post z t = 0

theorem start : Clear A f post 0 := by
  intro z hz hz' t _
  have : 0 ≤ z := by
    clear hz'
    induction hz with
    | start => exact le_rfl
    | step _ _ h ih => exact ih.trans h.le
  omega

theorem none_now (h : Clear A f post s) : sum A f post s = 0 := by
  apply Finset.sum_eq_zero
  intro z hz
  obtain ⟨hz,hb⟩ := Finset.mem_filter.mp hz
  exact h z hb (Finset.mem_Ico.mp hz).2 _ le_rfl

theorem clear_after (h : Clear A f post s) (hst : s ≤ t)
    (hpost : ∀ z, Boundaries A f 0 z → s ≤ z → z < t → ∀ k, t ≤ k → post z k = 0) :
    Clear A f post t := by
  intro z hz hzt k htk
  rcases lt_or_ge z s with hzs|hsz
  · exact h z hz hzs k (hst.trans htk)
  exact hpost z hz hsz hzt k htk

theorem delivered (h : Clear A f post s) (hs : Boundaries A f 0 s) (hs₀ : 0 ≤ s) (hst : s < t)
    (hpost : ∀ z, Boundaries A f 0 z → s < z → z < t → post z t = 0) :
    sum A f post t = post s t := by
  apply Finset.sum_eq_single_of_mem s (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hs₀,hst⟩,hs⟩)
  intro z hz hne
  obtain ⟨hz,hb⟩ := Finset.mem_filter.mp hz
  rcases hne.lt_or_gt with hzs|hsz
  · exact h z hb hzs _ hst.le
  exact hpost z hb hsz (Finset.mem_Ico.mp hz).2

theorem next_clear (hs : B.Reach f s) (h : Clear B.terminal f post s)
    (hz : ∀ t, B.next f s ≤ t → post s t = 0) :
    Clear B.terminal f post (B.next f s) := by
  apply clear_after _ _ _ h (B.positive f s).le
  intro z hb hle hlt
  rcases hle.eq_or_lt with rfl|h
  · exact hz
  exact (not_le.mpr hlt (Run.next_le hs hb h)).elim

end Delayed
end StarHeight
