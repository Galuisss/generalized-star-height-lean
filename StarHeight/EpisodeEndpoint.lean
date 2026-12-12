module

public import StarHeight.EpisodeDeep

@[expose] public section

namespace StarHeight
namespace EpisodeEndpoint

open scoped Classical

structure Scale where
  modulus : ℤ
  stride : ℤ
  width : ℤ
  restartLength : ℤ

def Scale.lower (E : Scale) (u : ℤ) : ℤ := E.restartLength - 25 * E.width + u * E.stride

def Scale.upper (E : Scale) (u : ℤ) : ℤ := E.restartLength - 20 * E.width + u * E.stride

def Scale.stop (E : Scale) : ℤ := E.restartLength - 12 * E.width

def Scale.roundState (E : Scale) (r : ℤ) : ℤ := (r - (r % E.modulus) * E.stride) % E.width

/-- The regular endpoint in the absence of the first terminal marker. -/
def Scale.unmarkedEnd (E : Scale) (base disagreement : ℤ) : Option ℤ :=
  let r := disagreement - base
  let u := r % E.modulus
  if r < E.lower u then some (base + E.restartLength - 2 * E.width + E.roundState r)
  else if r < E.upper u then some (disagreement + 15 * E.width)
  else none

def Scale.ordinaryFault (E : Scale) (w U : ℤ) (standard : Bool) (r : ℤ) : Prop :=
  let u := r % E.modulus
  let a := E.roundState r
  |r - E.lower u| ≤ w + U ∨ (E.upper u - (w + U) ≤ r ∧ r < E.upper u) ∨
    (r < E.lower u ∧
      if standard then a ≤ w ∨ E.width - w - U ≤ a
      else a ≤ w + U ∨ E.width - (w + U) ≤ a)

def Scale.markedBase (E : Scale) (origin marker : ℤ) : ℤ :=
  origin - 3 * E.width + E.roundState (marker - origin)

def Scale.markedEnd (E : Scale) (base : ℤ) (disagreement : Option ℤ) : ℤ :=
  match disagreement with
  | none => base + E.restartLength
  | some q =>
    if E.restartLength - 21 * E.width ≤ q - base ∧ q - base < E.stop then
      q + 15 * E.width
    else base + E.restartLength

def Scale.restartEnd (E : Scale) (base : ℤ) (disagreement : Option ℤ) : ℤ :=
  match disagreement with
  | none => base + E.restartLength
  | some q => if q - base < E.stop then q + 15 * E.width else base + E.restartLength

private theorem emod_of_add_in_range {x d m : ℤ}
    (hlo : 0 ≤ x % m + d) (hhi : x % m + d < m) :
    (x + d) % m = x % m + d := by
  rw [← Int.emod_add_emod, Int.emod_eq_of_lt hlo hhi]

/-- On matched residues, a rounded endpoint is unchanged while the remainder stays
inside the same interval of division. -/
theorem Scale.roundState_shift (E : Scale) {r r' : ℤ} (hmod : r' % E.modulus = r % E.modulus)
    (hlo : 0 ≤ E.roundState r + (r' - r))
    (hhi : E.roundState r + (r' - r) < E.width) :
    E.roundState r' = E.roundState r + (r' - r) := by
  dsimp only [Scale.roundState] at *
  rw [hmod, show r' - r % E.modulus * E.stride = r - r % E.modulus * E.stride + (r' - r) by ring]
  exact emod_of_add_in_range hlo hhi

/-- Arithmetic of the common guard for an unmarked regular endpoint. -/
theorem Scale.unmarkedEnd_shift (E : Scale) {base base' q w U : ℤ} (standard : Bool)
    (hreg : q - base < E.upper ((q - base) % E.modulus))
    (hmod : (q - base') % E.modulus = (q - base) % E.modulus)
    (hshift : -(w + U) ≤ (q - base') - (q - base) ∧ (q - base') - (q - base) ≤ w + U)
    (hstandard : standard = true → -w ≤ (q - base') - (q - base))
    (hgood : ¬ E.ordinaryFault w U standard (q - base)) :
    E.unmarkedEnd base' q = E.unmarkedEnd base q := by
  let r := q - base
  let r' := q - base'
  let u := r % E.modulus
  let a := E.roundState r
  have hq : r' - r = base - base' := by dsimp [r, r']; ring
  have hbranch : w + U < |r - E.lower u| := lt_of_not_ge (fun h => hgood (Or.inl h))
  have habove : r < E.upper u - (w + U) := lt_of_not_ge (fun h => hgood (Or.inr (Or.inl ⟨h, hreg⟩)))
  have hr' : r' < E.upper u := by
    change -(w + U) ≤ r' - r ∧ r' - r ≤ w + U at hshift
    omega
  have hlohi : r < E.lower u ↔ r' < E.lower u := by
    by_cases h : r < E.lower u
    · rw [abs_of_neg (sub_neg.mpr h)] at hbranch
      exact iff_of_true h (by omega)
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))] at hbranch
      exact iff_of_false h (by omega)
  by_cases h : r < E.lower u
  · have hclear : ¬ (if standard then a ≤ w ∨ E.width - w - U ≤ a
        else a ≤ w + U ∨ E.width - (w + U) ≤ a) :=
      fun hh => hgood (Or.inr (Or.inr ⟨h, hh⟩))
    have ha : 0 ≤ a + (r' - r) ∧ a + (r' - r) < E.width := by
      cases hs : standard
      · have hh : ¬ (a ≤ w + U ∨ E.width - (w + U) ≤ a) := by
          simpa only [hs, Bool.false_eq_true, ite_false] using hclear
        omega
      · have hh : ¬ (a ≤ w ∨ E.width - w - U ≤ a) := by
          exact fun hh => hclear (by rw [hs]; exact hh)
        have hl := hstandard hs
        omega
    have ha' := E.roundState_shift hmod ha.1 ha.2
    have ht : base' + E.restartLength - 2 * E.width + E.roundState r' =
        base + E.restartLength - 2 * E.width + E.roundState r := by
      rw [ha', hq]
      ring
    change (if r' < E.lower (r' % E.modulus) then _ else _) = (if r < E.lower u then _ else _)
    rw [hmod, ite_eq_left (hlohi.mp h), ite_eq_left h, ht]
  · have hn' : ¬ r' < E.lower u := fun h' => h (hlohi.mpr h')
    change (if r' < E.lower (r' % E.modulus) then _ else _) = (if r < E.lower u then _ else _)
    rw [hmod, ite_eq_right hn', ite_eq_right h, ite_eq_left hr', ite_eq_left hreg]

/-- The first marker fixes the absolute rounded base when the return is stable and
the rounding remainder has clearance. -/
theorem Scale.markedBase_shift (E : Scale) {s s' m w : ℤ}
    (hshift : |s' - s| ≤ w) (hmod : (m - s') % E.modulus = (m - s) % E.modulus)
    (hclear : w < E.roundState (m - s))
    (hclear' : E.roundState (m - s) < E.width - w) :
    E.markedBase s' m = E.markedBase s m := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hshift
  have hround := E.roundState_shift hmod (by omega : 0 ≤ E.roundState (m - s) + ((m - s') - (m - s)))
    (by omega : E.roundState (m - s) + ((m - s') - (m - s)) < E.width)
  rw [Scale.markedBase, Scale.markedBase, hround]
  ring

theorem Scale.regular_unmarked_bounds (E : Scale) {s base q e : ℤ}
    (hwidth : 0 < E.width) (hbase : s - E.width ≤ base ∧ base ≤ s)
    (hres : 0 ≤ ((q - base) % E.modulus) * E.stride ∧
      ((q - base) % E.modulus) * E.stride < E.width)
    (he : E.unmarkedEnd base q = some e) :
    E.restartLength - 11 * E.width ≤ e - s ∧ e - s ≤ E.restartLength + 4 * E.width := by
  dsimp only [Scale.unmarkedEnd] at he
  split at he
  · obtain rfl := Option.some.inj he
    have h₁ : 0 ≤ E.roundState (q - base) := Int.emod_nonneg _ hwidth.ne'
    have h₂ : E.roundState (q - base) < E.width := Int.emod_lt_of_pos _ hwidth
    omega
  · rename_i hlo
    split at he
    · rename_i hhi
      obtain rfl := Option.some.inj he
      dsimp [Scale.lower] at hlo
      dsimp [Scale.upper] at hhi
      omega
    · simp at he


/-- Choose the unique phase-correcting shift in the prescribed negative interval. -/
theorem negative_phase_adjustment {m p : ℕ} (hm : 0 < m) (hp : 0 < p)
    (s phase U : ℤ) (hcompat : (Nat.gcd m p : ℤ) ∣ phase - s) :
    ∃! α : ℤ, -U - (Nat.lcm m p : ℤ) < α ∧ α ≤ -U ∧
      (m : ℤ) ∣ α ∧ s + α ≡ phase [ZMOD (p : ℤ)] := by
  let L : ℤ := Nat.lcm m p
  have hL : 0 < L := by change (0 : ℤ) < (Nat.lcm m p : ℕ); exact_mod_cast Nat.lcm_pos hm hp
  have hmL : (m : ℤ) ∣ L := by change (m : ℤ) ∣ (Nat.lcm m p : ℤ); exact_mod_cast Nat.dvd_lcm_left m p
  have hpL : (p : ℤ) ∣ L := by change (p : ℤ) ∣ (Nat.lcm m p : ℤ); exact_mod_cast Nat.dvd_lcm_right m p
  obtain ⟨c, hc⟩ := hcompat
  let w : ℤ := (m : ℤ) * (Nat.gcdA m p * c)
  have hwm : (m : ℤ) ∣ w := dvd_mul_right _ _
  have hwp : (p : ℤ) ∣ phase - s - w := by
    refine ⟨Nat.gcdB m p * c, ?_⟩
    rw [hc, Nat.gcd_eq_gcd_ab]
    dsimp [w]
    ring
  let α := -U - (-U - w) % L
  have hα₀ : -U - L < α := by
    dsimp [α]
    linarith [Int.emod_lt_of_pos (-U-w) hL]
  have hα₁ : α ≤ -U := sub_le_self _ (Int.emod_nonneg _ hL.ne')
  have hαw : L ∣ w - α := by
    refine ⟨-((-U-w) / L), ?_⟩
    have hh := Int.emod_add_mul_ediv (-U - w) L
    dsimp [α]
    linarith
  have hαm : (m : ℤ) ∣ α := by
    have hh := dvd_sub hwm (hmL.trans hαw)
    rwa [sub_sub_cancel] at hh
  have hαp : s + α ≡ phase [ZMOD (p : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    have hh := dvd_add hwp (hpL.trans hαw)
    convert hh using 1
    ring
  refine ⟨α, ⟨hα₀, hα₁, hαm, hαp⟩, ?_⟩
  rintro β ⟨hβ₀, hβ₁, hβm, hβp⟩
  have hmAB : (m : ℤ) ∣ β - α := dvd_sub hβm hαm
  have hpAB : (p : ℤ) ∣ β - α := by
    have he := (hαp.trans hβp.symm).add_left (-s)
    exact Int.modEq_iff_dvd.mp (by simpa [← add_assoc] using he)
  have hLab : L ∣ β - α := Int.coe_lcm_dvd hmAB hpAB
  have hb : |β - α| < L := abs_lt.mpr ⟨by omega, by omega⟩
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hLab hb)


/-- All endpoint faults lie in the same residue band after subtracting their stride. -/
theorem Scale.ordinaryFault_close (E : Scale) {w U r : ℤ} {standard : Bool}
    (hU : 0 ≤ U) (hwidth : 0 < E.width) (hN : E.width ∣ E.restartLength)
    (hf : E.ordinaryFault w U standard r) :
    EpisodeDeep.CloseMod E.width (w+U) (r - (r % E.modulus) * E.stride) := by
  let u := r % E.modulus
  let z := r - u * E.stride
  have hz₀ : 0 ≤ z % E.width := Int.emod_nonneg _ hwidth.ne'
  have hz₁ : z % E.width < E.width := Int.emod_lt_of_pos _ hwidth
  have he := Int.emod_add_mul_ediv z E.width
  have hnear₀ (h : z % E.width ≤ w + U) : EpisodeDeep.CloseMod E.width (w + U) z := by
    refine ⟨z/E.width, ?_⟩
    rw [show z - (z / E.width) * E.width = z % E.width by rw [mul_comm]; omega,
      abs_of_nonneg hz₀]
    exact h
  have hnear₁ (h : E.width - (w + U) ≤ z % E.width) :
      EpisodeDeep.CloseMod E.width (w + U) z := by
    refine ⟨z/E.width + 1, ?_⟩
    rw [show z - (z / E.width + 1) * E.width = z % E.width - E.width by
      rw [add_mul, one_mul, mul_comm (z/E.width)]; omega, abs_of_neg (by omega)]
    omega
  obtain ⟨j, hj⟩ := hN
  rcases hf with hf | ⟨hf, hu⟩ | ⟨_, hf⟩
  · refine ⟨j - 25, ?_⟩
    have heq : z - (j - 25) * E.width = r - E.lower u := by
      dsimp [z, Scale.lower]
      rw [hj]
      ring
    rwa [heq]
  · refine ⟨j - 20, ?_⟩
    have heq : z - (j - 20) * E.width = r - E.upper u := by
      dsimp [z, Scale.upper]
      rw [hj]
      ring
    rw [heq, abs_of_neg (sub_neg.mpr hu)]
    omega
  · have hf' : z % E.width ≤ w + U ∨ E.width - (w + U) ≤ z % E.width := by
      cases standard
      · exact hf
      · change z % E.width ≤ w ∨ E.width - w - U ≤ z % E.width at hf
        omega
    exact hf'.elim hnear₀ hnear₁

/-- Distinct residues produce stride-separated rounding bands. -/
theorem card_rounding_faults {ι : Type*} (S : Finset ι) (r : ι → ℤ) {B ell R D : ℤ}
    (hB : 0 < B) (hell : 0 < ell) (hgap : D + 2 * R < ell)
    (hspan : ∀ i ∈ S, ∀ j ∈ S, |r i - r j| ≤ D)
    (hmod : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r i % B ≠ r j % B) :
    (S.filter fun i => EpisodeDeep.CloseMod (B*ell) R (r i - (r i % B) * ell)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi, hri⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj, hrj⟩ := Finset.mem_filter.mp hj
  by_contra hij
  obtain ⟨k, hk⟩ := hri.sub hrj
  let u := r i % B - r j % B
  let c := u + k * B
  have hcd : c ≠ 0 := by
    intro he
    have hdiv : B ∣ u := ⟨-k, by dsimp [c] at he; rw [mul_neg, mul_comm B k]; omega⟩
    have hlo (x) : 0 ≤ x % B := Int.emod_nonneg _ hB.ne'
    have hhi (x) : x % B < B := Int.emod_lt_of_pos _ hB
    have hi₀ := hlo (r i)
    have hj₀ := hlo (r j)
    have hi₁ := hhi (r i)
    have hj₁ := hhi (r j)
    have hclose : |u| < B := abs_lt.mpr ⟨by dsimp [u]; omega, by dsimp [u]; omega⟩
    exact hmod i hi j hj hij (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdiv hclose))
  have hb : |(r i - r j) - c * ell| ≤ R + R := by
    convert hk using 2
    dsimp [c, u]
    ring
  have ha : |c * ell| ≤ |r i - r j| + |(r i - r j) - c * ell| := by
    have he := abs_sub (r i - r j) ((r i - r j) - c * ell)
    simpa only [sub_sub_cancel] using he
  have he : ell ≤ |c * ell| := by
    rw [abs_mul, abs_of_pos hell]
    have hcc : 1 ≤ |c| := by
      have hh := abs_pos.mpr hcd
      omega
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcc hell.le
  linarith [hspan i hi j hj]

/-- The paper's normalization works in each residue class modulo the gcd of
the endpoint modulus and the period. -/
theorem normalize_phase {n B p : ℕ} (hn : 0 < n) (hB : 0 < B) (hp : 0 < p)
    (hc : n.Coprime p) (s phase U : ℤ)
    (hcompat : (Nat.gcd p B : ℤ) ∣ phase - s) :
    ∃! α : ℤ, -U - (Nat.lcm (n*B) p : ℤ) < α ∧ α ≤ -U ∧
      (↑(n*B) : ℤ) ∣ α ∧ s + α ≡ phase [ZMOD (p : ℤ)] := by
  apply negative_phase_adjustment (Nat.mul_pos hn hB) hp s phase U
  rwa [Nat.gcd_comm, hc.gcd_mul_left_cancel_right]

end EpisodeEndpoint
end StarHeight
