module

public import StarHeight.ContactState

/-! A contact uses the same continuation, including a shifted first
terminal seed in the unmarked row and the auxiliary seed in the marked row. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program
open OAI.GeneralizedStarHeight LocalMarkers WordIntervals
open EarlyState EpisodeTerminal EpisodeTerminal.Parameters DeepHead DeepStop DeepCross

variable {α W M : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N : ℕ}
  (P : Program α W M g K r d N) {f v : ℤ → α} {s a k t z : ℤ} {legal Δ mid}

theorem seed_control (S : Sender P.E f v legal Δ P.I s a (P.contactOrigin f s) mid)
    (hc : P.S.contact P.A f s = some (k,t)) :
    ∃ z, (P.E.evaluate f t).seed = some v ∧
      (P.E.evaluate f t).disagreement = P.E.nextMismatch f v z (P.pivot f v s) ∧
      (z = P.E.center t ∨ ∃ m, P.E.η f t = some m ∧ z = m+P.E.auxiliary) ∧
      AgreesOn f v z (P.E.center s) := by
  have hc' : P.contactOrigin f s = some t := by rw [contactOrigin,hc];rfl
  have ⟨hh,hn,_⟩ := P.contactOrigin_spec hc'
  have hbase := P.contact_base S hc
  cases hη : P.E.η f t with
  | none =>
    obtain ⟨v',hv',he⟩ := P.E.evaluate_unmarked hη
    obtain rfl := P.E.overlap_seeds S.seed hv' (P.overlap hn)
    have hn' := P.overlap hn
    have h₀ := abs_le.mp (show |P.E.center s - P.E.center t| ≤ P.E.searches.K by
      have := sq_nonneg (P.E.searches.d:ℤ);omega)
    refine ⟨P.E.center t,?_,?_,.inl rfl,fun i hi hi' => (P.E.seed_spec.mp hv').2 _ hi (by omega)⟩
    · rw [he]
      simp only [unmarked]
      cases hq : P.E.nextMismatch f v (P.E.center t) (P.E.normalize v t) with
      | none => rfl
      | some q => simp only; cases P.E.scale.unmarkedEnd (P.E.normalize v t) q <;> rfl
    · rw [hbase,he]
      simp only [unmarked]
      cases hq : P.E.nextMismatch f v (P.E.center t) (P.E.normalize v t) with
      | none => simp [restart,hh]
      | some q => simp only; cases P.E.scale.unmarkedEnd (P.E.normalize v t) q <;> simp [restart,hh,hq]
  | some m =>
    have hv := S.auxiliary_agrees t m hc' hη
    have h₀ : P.E.center s ≤ m+P.E.auxiliary :=
      (Scheme.MatchBounds.space P.S P.A P.geometry (f := f) hn hη).1
    refine ⟨m+P.E.auxiliary,?_,?_,.inr ⟨m,rfl,rfl⟩,fun i hi hi' => by omega⟩
    · rw [P.E.evaluate_marked hη]
      exact hv
    · rw [hbase,P.E.evaluate_marked hη]
      simp [marked,hv]

theorem contact_unbroken (S : Sender P.E f v legal Δ P.I s a (P.contactOrigin f s) mid)
    (hc : P.S.contact P.A f s = some (k,t))
    (ha : AgreesOn f v (P.E.center s) (P.pivot f v s + P.E.scale.stop)) :
    (P.E.evaluate f t).disagreement = none := by
  obtain ⟨z,_,hd,_,hag⟩ := P.seed_control S hc
  rw [hd]
  apply mismatch_none_of_agrees
  intro i hi hi'
  rcases lt_or_ge i (P.E.center s) with h|h
  · exact hag i hi h
  exact ha i h hi'

theorem contact_disagrees (S : Sender P.E f v legal Δ P.I s a (P.contactOrigin f s) mid)
    (hc : P.S.contact P.A f s = some (k,t))
    {q : ℤ} (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q)
    (hbound : P.E.center t ≤ q)
    (haux : ∀ m, P.E.η f t = some m → m+P.E.auxiliary ≤ q) :
    (P.E.evaluate f t).seed = some v ∧ (P.E.evaluate f t).disagreement =
      if q-P.pivot f v s < P.E.scale.stop then some q else none := by
  obtain ⟨z,hv,hd,hz,hag⟩ := P.seed_control S hc
  have hle : z ≤ q := by
    rcases hz with rfl|⟨m,hm,rfl⟩
    · exact hbound
    exact haux m hm
  have hq' : MarkerSearch.FirstAfter {i | f i ≠ v i} z q := by
    refine ⟨hq.1,hle,?_⟩
    intro i hi hi'
    rcases lt_or_ge i (P.E.center s) with h|h
    · exact (hi (hag i hi' h)).elim
    exact hq.2.2 i hi h
  rw [hd,nextMismatch,first_mismatch_from_disagreement hq']
  exact ⟨hv,if_congr (by omega) rfl rfl⟩

end StarHeight.EarlyPlan.Program
