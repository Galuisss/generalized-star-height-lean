module

public import StarHeight.EpisodeOuterCoverage
public import OAI.Computability.StarHeight.SuffixDecoder

@[expose] public section

namespace StarHeight
namespace EpisodeOuter

open OAI.GeneralizedStarHeight WordIntervals LocalMarkers EpisodeLocal
open scoped Classical

variable {α M : Type*} [Monoid M] [Fintype M]

omit [Monoid M] [Fintype M] in
theorem markerless_window {d K : ℕ} (R : LocalMarkers.Rule α d K)
    (hd : 2 ≤ d) (hK : 3*d^2 < K) (W : Window) {f : ℤ → α} {t u : ℤ}
    (hMark : W.markers = R.markers f)
    (hLength : 2 * (d : ℤ) ≤ W.right u-W.left u+W.extension)
    (hFault : ¬ W.Fault t u) (hempty : outerSearch W t u = none) :
    ∃ v : ℤ → α, (∃ p : ℕ, 0 < p ∧ p < d ∧ Function.Periodic v (p : ℤ)) ∧
      AgreesOn f v (t+W.center+W.left u+d)
        (t+W.center+W.right u+W.extension-d+K) := by
  let l := t+W.center+W.left u
  let H := W.right u-W.left u
  have hR : l+H=t+W.center+W.right u := by dsimp [l,H]; ring
  have hNo : ∀ x, l ≤ x → x ≤ l+H+W.extension → x ∉ R.markers f := by
    intro x hx hx' hm
    apply hFault
    right
    refine ⟨?_,x,?_ ,hx,hx'⟩
    · change MarkerSearch.search W.markers l (l+H) = none
      rw [hR]
      exact hempty
    · rwa [hMark]
  obtain ⟨v,hv,he⟩ := PeriodicCuts.markerless_run R hd hK f l H W.extension hLength hNo
  exact ⟨v,hv,by simpa only [hR] using he⟩

omit [Monoid M] [Fintype M] in
theorem markerless_reference {d K : ℕ} (R : LocalMarkers.Rule α d K)
    (hK : d ≤ K) {f : ℤ → α} {z : ℤ}
    (hEmpty : MarkerSearch.search (R.markers f) (z-d) (z+d) = none) :
    ∃ v : ℤ → α, ShortContinuation d K f z v := by
  have hNo : ∀ x, z-d ≤ x → x ≤ z+d → x ∉ R.markers f :=
    fun x hx hx' hm => MarkerSearch.search_none.mp hEmpty x hm hx hx'
  exact short_continuation_exists hK f z (R.periodic f z hNo)

/-- The sender's prefix product is constant along the scheduled periodic progression. -/
theorem prefix_progression (T : FreeMonoid α →* M) {f v : ℤ → α} {p B R : ℕ}
    (hp : Function.Periodic v (p : ℤ)) {s k : ℤ}
    (hs : s ≤ k-Fintype.card M*p)
    (hAg : AgreesOn f v (k-Fintype.card M*p)
      (k + ((R*B*(Fintype.card M).factorial*p : ℕ) : ℤ))) :
    ∀ i ≤ R, product T f s (k+((i*p*(Fintype.card M).factorial*B : ℕ) : ℤ)) = product T f s k := by
  intro i hi
  have hstep₀ : (i*B*(Fintype.card M).factorial*p : ℕ) ≤ R*B*(Fintype.card M).factorial*p :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi))
  have hstep : (i*p*(Fintype.card M).factorial*B : ℕ) = i*B*(Fintype.card M).factorial*p := by ring
  have hstep' : ((i*B*(Fintype.card M).factorial : ℕ) : ℤ)*p =
      (i*B*(Fintype.card M).factorial*p : ℕ) := by push_cast; rfl
  have hbound : k + ((i*B*(Fintype.card M).factorial : ℕ) : ℤ)*p ≤
      k + ((R*B*(Fintype.card M).factorial*p : ℕ) : ℤ) := by
    rw [hstep']
    have hh : ((i*B*(Fintype.card M).factorial*p : ℕ) : ℤ) ≤
      ((R*B*(Fintype.card M).factorial*p : ℕ) : ℤ) := by exact_mod_cast hstep₀
    omega
  rw [hstep, ←hstep']
  exact PeriodicCuts.fixed_prefix T hp s k (i*B) hs (fun x hx hx' => hAg x hx (hx'.trans_le hbound))

end EpisodeOuter
end StarHeight
