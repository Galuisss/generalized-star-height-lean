module

public import StarHeight.DeepCross

@[expose] public section

namespace StarHeight.DeepRounding

open EpisodeDeep EpisodeTerminal EpisodeEndpoint

variable {α V : Type*} [AddCommGroup V]

/-- The two early-receiver tests use the same expression, with the respective
shift and extra endpoint residue carried by the deep index. -/
def Fine (E : Scale) (D z a b : ℤ) : Prop :=
  CloseMod E.width D (z + a - (((z + a) % E.modulus) + b) * E.stride)

theorem fine_plain (E : Scale) {w U r D : ℤ} {standard : Bool}
    (hU : 0 ≤ U) (hwidth : 0 < E.width) (hN : E.width ∣ E.restartLength)
    (hD : w + U ≤ D) (hf : E.ordinaryFault w U standard r) :
    Fine E D r 0 0 := by
  unfold Fine
  simpa only [add_zero] using (E.ordinaryFault_close hU hwidth hN hf).mono hD

theorem fine_unmarked (E : Scale) {w U r D h s αs αh : ℤ} {standard : Bool}
    (hU : 0 ≤ U) (hwidth : 0 < E.width) (hN : E.width ∣ E.restartLength)
    (hs : E.modulus ∣ αs) (hh : E.modulus ∣ αh)
    (hShift : |αs - αh| ≤ U) (hD : w + 2 * U ≤ D)
    (hf : E.ordinaryFault w U standard r) :
    Fine E D (r + (s + αs) - (h + αh)) (h - s) 0 := by
  let z := r + (s + αs) - (h + αh)
  have he : z + (h - s) - r = αs - αh := by dsimp [z]; ring
  have hmod : r ≡ z + (h - s) [ZMOD E.modulus] :=
    Int.modEq_iff_dvd.mpr (he.symm ▸ dvd_sub hs hh)
  have h' := (E.ordinaryFault_close hU hwidth hN hf).add
    (show CloseMod E.width U (αs - αh) from ⟨0, by simpa using hShift⟩)
  unfold Fine
  change CloseMod E.width D (z + (h - s) - (((z + (h - s)) % E.modulus) + 0) * E.stride)
  rw [add_zero, ← hmod]
  have hr : (w + U) + U ≤ D := by omega
  convert h'.mono hr using 1
  omega

private theorem modulus_dvd_markedBase (E : Scale) (hπ : E.width = E.modulus * E.stride)
    (hs : E.stride ≡ 1 [ZMOD E.modulus]) (h m : ℤ) :
    E.modulus ∣ E.markedBase h m - h := by
  let u := (m - h) % E.modulus
  let z := m - h - u * E.stride
  have hu : (m - h) ≡ u [ZMOD E.modulus] := by dsimp [u, Int.ModEq]; rw [Int.emod_emod]
  have hzero : z ≡ 0 [ZMOD E.modulus] := by
    have hm : u * E.stride ≡ u * 1 [ZMOD E.modulus] := Int.ModEq.mul_left _ hs
    simpa only [mul_one, sub_self] using hu.sub hm
  have hdiv := Int.modEq_zero_iff_dvd.mp hzero
  have hWidth : E.modulus ∣ E.width := hπ ▸ dvd_mul_right _ _
  have hf : E.modulus ∣ z % E.width := by
    have hz := Int.emod_add_mul_ediv z E.width
    have h₂ : E.modulus ∣ E.width * (z / E.width) := hWidth.mul_right _
    have h := dvd_sub hdiv h₂
    rwa [show z - E.width * (z / E.width) = z % E.width by omega] at h
  have hd := dvd_sub hf (hWidth.mul_left 3)
  change E.modulus ∣ z % E.width - 3 * E.width at hd
  unfold Scale.markedBase Scale.roundState
  change E.modulus ∣ h - 3 * E.width + z % E.width - h
  rw [show h - 3 * E.width + z % E.width - h = z % E.width - 3 * E.width by ring]
  exact hd

theorem marked_base_dvd (A : Parameters α V) (H : A.Bounds) {f v : ℤ → α} {h m : ℤ}
    (hseed : A.adjustmentSeed f (m + A.auxiliary) = some v)
    (hstride : A.scale.stride ≡ 1 [ZMOD A.scale.modulus])
    (hnorm : A.scale.modulus ∣ A.normalize v (A.scale.markedBase h m) - A.scale.markedBase h m) :
    A.scale.modulus ∣ (A.marked f h m).base - h := by
  rw [DeepHead.marked_base_eq_of_auxiliary A hseed]
  have hh := modulus_dvd_markedBase A.scale H.width hstride h m
  have he := dvd_add hnorm hh
  convert he using 1
  omega

theorem fine_marked (A : Parameters α V) {f v : ℤ → α} {w U H r D h s m αs : ℤ}
    {standard : Bool}
    (hU : 0 ≤ U) (hwidth : 0 < A.scale.width) (hN : A.scale.width ∣ A.scale.restartLength)
    (hseed : A.adjustmentSeed f (m + A.auxiliary) = some v)
    (hs : A.scale.modulus ∣ αs) (hh : A.scale.modulus ∣ (A.marked f h m).base - h)
    (hShift : |αs - (A.normalize v (A.scale.markedBase h m) - A.scale.markedBase h m)| ≤ U)
    (hMarker : |m - h| ≤ H) (hD : w + 2 * U + H ≤ D)
    (hf : A.scale.ordinaryFault w U standard r) :
    Fine A.scale D (r + (s + αs) - (A.marked f h m).base) (h - s)
      ((m - h) % A.scale.modulus) := by
  let base := (A.marked f h m).base
  let z := r + (s + αs) - base
  let α₀ := A.normalize v (A.scale.markedBase h m) - A.scale.markedBase h m
  let u := (m - h) % A.scale.modulus
  let δ := αs - α₀ - (m - h)
  have he : z + (h - s) - r = αs - (base - h) := by dsimp [z]; ring
  have hmod : r ≡ z + (h - s) [ZMOD A.scale.modulus] :=
    Int.modEq_iff_dvd.mpr (he.symm ▸ dvd_sub hs hh)
  have hbase : base - h ≡ m - h - u * A.scale.stride + α₀ [ZMOD A.scale.width] :=
    DeepHead.marked_base_rounding A hseed
  have hclose : CloseMod A.scale.width (U + H) δ := by
    refine ⟨0, ?_⟩
    simp only [zero_mul, sub_zero]
    exact (abs_sub _ _).trans (add_le_add hShift hMarker)
  have hf' := (A.scale.ordinaryFault_close hU hwidth hN hf).add hclose
  change CloseMod A.scale.width D (z + (h - s) -
    (((z + (h - s)) % A.scale.modulus) + u) * A.scale.stride)
  rw [← hmod]
  have hcong : z + (h - s) - ((r % A.scale.modulus) + u) * A.scale.stride ≡
      r - (r % A.scale.modulus) * A.scale.stride + δ [ZMOD A.scale.width] := by
    have he' : z + (h - s) - ((r % A.scale.modulus) + u) * A.scale.stride =
        (r + αs - ((r % A.scale.modulus) + u) * A.scale.stride) - (base - h) := by
      dsimp [z]
      ring
    rw [he']
    have hh' := (Int.ModEq.refl (r + αs - ((r % A.scale.modulus) + u) * A.scale.stride)).sub hbase
    convert hh' using 1
    dsimp [δ]
    ring
  exact ((CloseMod.congr hcong).mpr hf').mono (by omega)

end StarHeight.DeepRounding
