module

public import StarHeight.ParamsAssembly

/-! The common clock and stride residues, and the common width residue on small templates. -/

@[expose] public section

open OAI.GeneralizedStarHeight
open scoped Classical

namespace StarHeight.Params.EarlyScales.Concrete

variable {α M : Type*} [Fintype α] [Monoid M] [Fintype M]
  {g K r k : ℕ}
  {C : EpisodeCompetition.Compact (EarlyPlan.Label M g K) K r}
  {j : EarlyPlan.Label M g K → Fin g}
  {S : EarlyScales C g (Fintype.card M) j} {ε : Fin k → ℤ}
  {T : FreeMonoid α →* M} {E : ℤ} (B : Concrete S ε T E)

theorem offsets_same_stride (c c' : Template α B.clocks.terminalSizes.spacing) (i : Fin k) :
    B.offsets c i ≡ B.offsets c' i [ZMOD (B.ell : ℤ)] :=
  (B.offset_actual c i).2.1.trans (B.offset_actual c' i).2.1.symm

theorem offsets_same_clock (c c' : Template α B.clocks.terminalSizes.spacing) (i : Fin k) :
    B.offsets c i ≡ B.offsets c' i [ZMOD (B.clocks.final.period : ℤ)] :=
  (B.offset_actual c i).1.trans (B.offset_actual c' i).1.symm

theorem offsets_endpoint_modulus (c : Template α B.clocks.terminalSizes.spacing) (i : Fin k) :
    B.offsets c i ≡ B.phases.trial c [ZMOD ((2:ℤ)^r)] := by
  have h := S.outerMod_dvd.trans (Nat.dvd_lcm_left S.outerMod (c.period*(Fintype.card M).factorial))
  have hd : ((2:ℤ)^r) ∣ ((S.outerMod.lcm (c.period*(Fintype.card M).factorial) : ℕ) : ℤ) := by exact_mod_cast h
  exact (B.offset_actual c i).2.2.1.of_dvd hd

theorem offsets_same_width_small {c c' : Template α B.clocks.terminalSizes.spacing}
    (h : c.period < S.periodFloor) (h' : c'.period < S.periodFloor) (i : Fin k) :
    B.offsets c i ≡ B.offsets c' i [ZMOD ((2:ℤ)^r*B.ell)] := by
  have hBe := B.offsets_endpoint_modulus c i
  have hBe' := B.offsets_endpoint_modulus c' i
  rw [(B.small c h).1] at hBe
  rw [(B.small c' h').1] at hBe'
  have hCoprime : ((2:ℤ)^r).natAbs.Coprime (B.ell : ℤ).natAbs := by
    rw [Int.natAbs_pow]
    exact B.ell_coprime.symm
  exact (Int.modEq_and_modEq_iff_modEq_mul hCoprime).mp
    ⟨hBe.trans hBe'.symm,B.offsets_same_stride c c' i⟩

end StarHeight.Params.EarlyScales.Concrete
