module

public import StarHeight.HeadData

/-! A local fault always supplies a marker in one of the two reference
bands. An ordinary window need not carry its own priority reference. -/

@[expose] public section
namespace StarHeight.EpisodeTerminal
open OAI.GeneralizedStarHeight LocalMarkers EpisodeLocal
open scoped Classical

variable {α W : Type*} [AddCommGroup W] (A : Parameters α W)
  {f : ℤ → α} {s : ℤ} {g : ℕ}

def terminalBand : Band α :=
  let radius := 3 * (A.searches.d : ℤ) + (A.searches.B-1)*A.searches.S + A.span
  ⟨_,_,A.searches.rule,A.center 0 - radius,A.center 0 + radius⟩

theorem unstable_hit {S : Set ℤ} {B D w z c : ℤ} (hB : 0 < B) (hD : 0 ≤ D)
    (h : EndSearch.Unstable S B D c z w) :
    ∃ m ∈ S, |m-z| ≤ c+(B-1)*D+w := by
  obtain ⟨v,_,hv,hne⟩ := h
  cases hm : EndSearch.search S B D c z with
  | some m =>
    have he := ((EndSearch.search_some hB hD).mp hm).1
    exact ⟨m,he.1,(he.2.trans (EndSearch.width_bounds hB hD).2).trans
      (le_add_of_nonneg_right ((abs_nonneg _).trans hv))⟩
  | none =>
    cases hn : EndSearch.search S B D c (z+v) with
    | none => exact (hne (hm.trans hn.symm)).elim
    | some m =>
      have he := ((EndSearch.search_some hB hD).mp hn).1
      have hm' := he.2.trans (EndSearch.width_bounds hB hD).2
      refine ⟨m,he.1,?_⟩
      rw [show m-z = m-(z+v)+v by ring]
      exact (abs_add_le ..).trans (add_le_add hm' hv)

theorem terminal_hit (hspan : 0 ≤ A.span) (h : A.headFault f s) :
    (terminalBand A).Hit f s ∨ A.localFault f (s + A.lag) := by
  have hit {c : ℤ} (hc : c ≤ 3*A.searches.d) {m : ℤ} (hm : m ∈ A.searches.rule.markers f)
      (hbound : |m-A.center s| ≤ c+(A.searches.B-1)*A.searches.S+A.span) :
      (terminalBand A).Hit f s := by
    refine ⟨m,hm,?_⟩
    have := abs_le.mp hbound
    simp only [terminalBand,Parameters.center] at this ⊢
    omega
  rcases h with (hu|hu)|h|⟨m,h,_⟩|⟨m,h,_⟩
  · obtain ⟨m,hm,he⟩ := unstable_hit A.searches.B_pos A.searches.S_nonneg hu
    exact .inl (hit (by omega) hm he)
  · obtain ⟨m,hm,he⟩ := unstable_hit A.searches.B_pos A.searches.S_nonneg hu
    exact .inl (hit le_rfl hm he)
  · exact .inr h
  · have he := ((EndSearch.search_some A.searches.B_pos A.searches.S_nonneg).mp h).1
    exact .inl (hit (by omega) he.1 ((he.2.trans (EndSearch.width_bounds
      A.searches.B_pos A.searches.S_nonneg).2).trans (le_add_of_nonneg_right hspan)))
  · have he := ((EndSearch.search_some A.searches.B_pos A.searches.S_nonneg).mp h).1
    exact .inl (hit le_rfl he.1 ((he.2.trans (EndSearch.width_bounds
      A.searches.B_pos A.searches.S_nonneg).2).trans (le_add_of_nonneg_right hspan)))

structure ReferenceBands (α : Type*) where
  d₁ : ℕ
  K₁ : ℕ
  d₂ : ℕ
  K₂ : ℕ
  left : Rule α d₁ K₁
  right : Rule α d₂ K₂
  a : ℤ
  b : ℤ
  width : ℤ
  slope : ℤ
  span : ℤ
  slope_nonneg : 0 ≤ slope
  span_nonneg : 0 ≤ span

namespace ReferenceBands
variable (R : ReferenceBands α)
def refs (f : ℤ → α) : References :=
  ⟨R.left.markers f,R.a,R.d₁,R.right.markers f,R.b,R.width,R.slope,R.d₂,R.span⟩

def first (lag : ℤ) : Band α :=
  ⟨_,_,R.left,lag+R.a-R.d₁,lag+R.a+R.d₁⟩

def last (lag B : ℤ) : Band α :=
  let r := R.width+(B-1)*R.slope+R.span
  ⟨_,_,R.right,lag+R.b-r,lag+R.b+r⟩

theorem local_hit (lag : ℤ) {B : ℤ} (hB : 0 < B)
    {O : Fin (g+1) → Window} {X : Window}
    (h : Fault (R.refs f) O X B (s+lag)) :
    (R.first lag).Hit f s ∨ (R.last lag B).Hit f s := by
  have right {m : ℤ} (hm : m ∈ R.right.markers f)
      (he : |m-(s+lag+R.b)| ≤ R.width+(B-1)*R.slope+R.span) :
      (R.last lag B).Hit f s := by
    refine ⟨m,hm,?_⟩
    have := abs_le.mp he
    simp only [last]
    omega
  rcases h with h|⟨m,hm,_⟩
  · obtain ⟨m,hm,he⟩ := unstable_hit hB R.slope_nonneg h
    exact .inr (right hm he)
  · unfold References.select at hm
    cases hl : (R.refs f).left (s+lag) with
    | some m' =>
      obtain ⟨⟨he,h₁,_⟩,h₂⟩ := MarkerSearch.search_some.mp hl
      refine .inl ⟨m',he,?_⟩
      simp only [first,refs] at h₁ h₂ ⊢
      omega
    | none =>
      rw [hl] at hm
      have he := ((EndSearch.search_some hB R.slope_nonneg).mp hm).1
      exact .inr (right he.1 ((he.2.trans (EndSearch.width_bounds hB
        R.slope_nonneg).2).trans (le_add_of_nonneg_right R.span_nonneg)))

def bands (outerMod : ℤ) : Fin 3 → Band α :=
  ![terminalBand A,R.first A.lag,R.last A.lag outerMod]

theorem witness {outerMod : ℤ} (hOuterMod : 0 < outerMod) (hspan : 0 ≤ A.span) {O : Fin (g+1) → Window} {X : Window}
    (hlocal : A.localFault f (s+A.lag) → Fault (R.refs f) O X outerMod (s+A.lag))
    (h : A.headFault f s) : ∃ i, (bands A R outerMod i).Hit f s := by
  rcases terminal_hit A hspan h with h|h
  · exact ⟨0,h⟩
  rcases R.local_hit A.lag hOuterMod (hlocal h) with h|h
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

end ReferenceBands
end StarHeight.EpisodeTerminal
