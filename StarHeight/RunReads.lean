module

public import StarHeight.Delayed

/-! A local proof at each true boundary suffices for a transmission.
The physical factorization only has access to the indicated subwords. -/

@[expose] public section
namespace StarHeight.Run
open OAI.GeneralizedStarHeight WordIntervals
open EpisodeTerminal.Parameters DeepTracking
open scoped Computability

variable {α V U R J : Type*} [AddCommGroup V] [AddCommGroup U]
  (B : Run α V U R) (C : Transmission α U J)
  (f : ℤ → α) (e : ℤ) (x : U)

/-- The extra condition at an interior join may include a promised prefix
and the absence of pending translations. -/
structure Reads (ready plan : ℤ → J → Prop) : Prop where
  start : ready 0 (C.start x)
  can_start : plan 0 (C.start x)
  last : ∀ s j y, B.Reach f s → s < e → ready s j →
    piece f s e ∈ C.last j y → y = B.state f e x e
  step : ∀ s j t k, B.Reach f s → s < t → t < e → ready s j →
    piece f s t ∈ C.step j k → (∃ p ∈ C.send k, p <+: piece f t e) →
    B.Reach f t ∧ ready t k
  cover : ∀ s j, B.Reach f s → s < e → ready s j → plan s j →
    piece f s e ∈ C.last j (B.state f e x e) ∨
    ∃ t k, s < t ∧ t < e ∧ piece f s t ∈ C.step j k ∧ B.Reach f t ∧ ready t k ∧ plan t k

def located (ready : ℤ → J → Prop) (j : J) (w : List α) :=
  ∃ s, B.Reach f s ∧ s < e ∧ ready s j ∧ piece f s e = w

theorem divide {s : ℤ} {u v : List α} (hs : s ≤ e) (h : piece f s e = u ++ v) :
    s + (u.length:ℤ) + v.length = e ∧ piece f s (s+u.length) = u ∧
      piece f (s+u.length) e = v := by
  have he := length_piece (f := f) hs
  rw [h,List.length_append,Nat.cast_add] at he
  have hw : Realizes (u++v) s f := h ▸ (realizes_segment _ _ (e-s).toNat)
  have heq : s + (u.length:ℤ) + v.length = e := by omega
  exact ⟨heq,realizes_piece hw.append_left,heq ▸ realizes_piece hw.append_right⟩

theorem Reads.invariant {ready plan : ℤ → J → Prop} (h : B.Reads C f e x ready plan) :
    C.Invariant (B.located f e ready) (B.located f e (fun s j => ready s j ∧ plan s j))
      (B.state f e x e) := by
  constructor
  · rintro j w y ⟨s,hs,hse,hr,rfl⟩ hw
    exact h.last s j y hs hse hr hw
  · rintro j k u v ⟨s,hs,hse,hr,he⟩ hu ⟨p,hp,hpre⟩
    obtain ⟨hv,hu',hv'⟩ := divide f e hse.le he
    have hpos := C.step_pos hu
    have hn := List.length_pos_of_ne_nil (show p ≠ [] from fun h0 => C.positive k (h0 ▸ hp))
    have hl := hpre.length_le
    have he' : s+(u.length:ℤ) < e := by omega
    have ⟨hb,hk⟩ := h.step s j (s+u.length) k hs (by omega) he' hr
      (by rwa [hu']) ⟨p,hp,by rwa [hv']⟩
    exact ⟨_,hb,he',hk,hv'⟩
  · rintro j w ⟨s,hs,hse,⟨hr,hp⟩,rfl⟩
    rcases h.cover s j hs hse hr hp with he|⟨t,k,hst,hte,hu,ht,hk⟩
    · exact .inl he
    exact .inr ⟨k,_,_,piece_append f hst.le hte.le,hu,t,ht,hte,hk,rfl⟩

/-- Each interior boundary recovers an actual codeword from the same
physical parsing. -/
def Pieces (D : Language α) : Prop :=
  ∀ s, B.Reach f s → s < e → piece f s (B.next f s) ∈ D

theorem pieces_of_parsing {D : Language α} (hD : B.Parses D)
    {es : List (List α)} (h : EpisodeAlgebra.AllIn D es)
    {s : ℤ} (hs : B.Reach f s) (hw : Realizes es.flatten s f)
    (t : ℤ) (ht : B.Reach f t) (hle : s ≤ t) (hhi : t < s+es.flatten.length) :
    piece f t (B.next f t) ∈ D := by
  induction es generalizing s with
  | nil => simp at hhi;omega
  | cons w es ih =>
    rw [List.flatten_cons] at hw hhi
    have hm := h w (by simp)
    obtain ⟨hn,hskip⟩ := hD w hm _ _ hw.append_left
    rcases hle.eq_or_lt with rfl|hlt
    · rwa [hn,realizes_piece hw.append_left]
    have hb : B.Reach f (s+w.length) := Boundaries.advance hs hskip hn (hn ▸ B.positive f s)
    have hle' := Run.next_le hs ht hlt
    rw [hn] at hle'
    rw [List.length_append,Nat.cast_add,← add_assoc] at hhi
    exact ih (fun u hu => h u (by simp [hu])) hb hw.append_right hle' hhi

theorem pieces [Nonempty α] {D : Language α} (hD : B.Parses D)
    {es : List (List α)} (h : EpisodeAlgebra.AllIn D es) :
    B.Pieces (streamOf es.flatten) es.flatten.length D := by
  intro t ht hlt
  exact B.pieces_of_parsing _ hD h .start (streamOf_realizes es.flatten)
    t ht (Run.reachable_nonneg ht) (by rwa [zero_add])

noncomputable def inner [Nonempty α] [Finite α] {S : Type*}
    {D : Language α} {G : List α → S → S}
    (hD : B.Parses D) (embed : S → U) (hi : Function.Injective embed)
    (hl : ∀ w ∈ D, ∀ x, B.act w (embed x) = embed (G w x))
    (read : ∀ f e x, 0 < e → B.Reach f e → B.Pieces f e D → ∃ ready plan, B.Reads C f e x ready plan) :
    InnerData D C.factors G U := by
  refine C.inner embed hi B.step (fun w _ => map_zero (B.act w)) hl B.shift ?_
  intro es h hn x
  obtain ⟨he,hout⟩ := B.output hD h x
  have hp : 0 < (es.flatten.length:ℤ) := by exact_mod_cast List.length_pos_of_ne_nil hn
  obtain ⟨ready,plan,hread⟩ := read _ _ x hp he (B.pieces hD h)
  have hpiece : piece (streamOf es.flatten) 0 es.flatten.length = es.flatten := by
    simpa only [zero_add] using realizes_piece (streamOf_realizes es.flatten)
  exact ⟨_,_,⟨0,.start,hp,hread.start,hpiece⟩,⟨0,.start,hp,⟨hread.start,hread.can_start⟩,hpiece⟩,
    hout ▸ hread.invariant B C _ _ x⟩

end StarHeight.Run
