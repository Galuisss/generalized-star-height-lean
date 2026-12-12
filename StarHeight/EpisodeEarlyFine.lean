module

public import StarHeight.EpisodeEarlyReject

@[expose] public section

namespace StarHeight.DeepExclusion

open EpisodeDeep EpisodeEndpoint DeepRounding DeepFilter
open scoped Classical

variable {ι : Type*}

theorem fine_projects (E : Scale) {D z a b : ℤ} (hw : E.width = E.modulus*E.stride)
    (hf : Fine E D z a b) : CloseMod E.stride D (z+a) := by
  obtain ⟨j,h⟩ := hf
  refine ⟨(z+a)%E.modulus+b+j*E.modulus,?_⟩
  rw [hw] at h
  convert h using 1
  congr 1
  ring

theorem fine_same_shift_unique (E : Scale) {D x a b p p' W : ℤ}
    (hm : 0 < E.modulus) (hw : E.width = E.modulus*E.stride)
    (hW : W+2*D < E.stride) (hs : |p-p'| ≤ W) (hResidue : p ≡ p' [ZMOD E.modulus] → p=p')
    (hp : Fine E D (x-p) a b) (hq : Fine E D (x-p') a b) : p = p' := by
  let rp := (x-p+a)%E.modulus
  let rq := (x-p'+a)%E.modulus
  obtain ⟨j,hj⟩ := hp.sub hq
  have he : |p'-p-((rp-rq)+j*E.modulus)*E.stride| ≤ D+D := by
    convert hj using 1
    unfold rp rq
    rw [hw]
    congr 1
    ring
  have hD : 0 ≤ D+D := (abs_nonneg _).trans he
  have hPos : 0 < E.stride := by have := (abs_nonneg _).trans hs; omega
  have hk : (rp-rq)+j*E.modulus = 0 := by
    by_contra hn
    have hAtLeast : 1 ≤ |(rp-rq)+j*E.modulus| := by exact Int.one_le_abs hn
    have hMult : E.stride ≤ |((rp-rq)+j*E.modulus)*E.stride| := by
      rw [abs_mul,abs_of_pos hPos]
      exact le_mul_of_one_le_left hPos.le hAtLeast
    have hS : |p'-p| ≤ W := by rwa [abs_sub_comm]
    have ht := abs_sub (p'-p) (p'-p-((rp-rq)+j*E.modulus)*E.stride)
    have hEq : p'-p-(p'-p-((rp-rq)+j*E.modulus)*E.stride) = ((rp-rq)+j*E.modulus)*E.stride := by ring
    rw [hEq] at ht
    omega
  have hrp := Int.emod_nonneg (x-p+a) hm.ne'
  have hrp' := Int.emod_lt_of_pos (x-p+a) hm
  have hrq := Int.emod_nonneg (x-p'+a) hm.ne'
  have hrq' := Int.emod_lt_of_pos (x-p'+a) hm
  have hEq : rp = rq := by
    have hj' : rp-rq = (-j)*E.modulus := by rw [neg_mul]; omega
    have hdiv : E.modulus ∣ rp-rq := ⟨-j,by rw [mul_comm]; exact hj'⟩
    change 0 ≤ rp at hrp
    change rp < E.modulus at hrp'
    change 0 ≤ rq at hrq
    change rq < E.modulus at hrq'
    have hAbs : |rp-rq| < E.modulus := abs_lt.mpr ⟨by omega,by omega⟩
    have hZ : ((rp-rq).natAbs : ℤ) < (E.modulus.natAbs : ℤ) := by
      simpa only [Int.natCast_natAbs,abs_of_pos hm] using hAbs
    have hNat : (rp-rq).natAbs < E.modulus.natAbs := by exact_mod_cast hZ
    exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv hNat)
  have hh : (x-p+a) ≡ (x-p'+a) [ZMOD E.modulus] := hEq
  apply hResidue
  have hg := (Int.ModEq.refl (x+a)).sub hh
  simpa only [show x+a-(x-p+a)=p by ring,show x+a-(x-p'+a)=p' by ring] using hg

set_option maxHeartbeats 550000 in
/-- Reducing modulo the stride isolates one deep index. At that index each
of the two possible shifts can reject one early offset. -/
theorem fine_loss_count (E : Scale) (J : Finset ι) (P : Positions ι) (Q : Finset ℤ)
    (D W A x : ℤ) (hm : 0 < E.modulus) (hw : E.width = E.modulus*E.stride)
    (hs : ∀ p ∈ Q, ∀ q ∈ Q, |p-q| ≤ W) (hW : W+2*D < E.stride)
    (hResidue : ∀ p ∈ Q, ∀ q ∈ Q, p ≡ q [ZMOD E.modulus] → p=q)
    (hShift : ∀ i ∈ J, |P.roundShift i| ≤ A) (hA : 0 ≤ A)
    (hFar : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ¬ CloseMod E.stride (2*(D+A)+W) (P.offset i-P.offset j)) :
    (Q.filter fun p => ∃ i ∈ J, ∃ a b : ℤ,
      ((a = 0 ∧ b = 0) ∨ (a = P.roundShift i ∧ b = P.roundResidue i)) ∧
       Fine E D (x-p+P.offset i) a b).card ≤ 2 := by
  let G (i : ι) (p : ℤ) : Prop :=
    Fine E D (x-p+P.offset i) 0 0 ∨ Fine E D (x-p+P.offset i) (P.roundShift i) (P.roundResidue i)
  have hRed (i : ι) (hi : i ∈ J) (p : ℤ) (hp : G i p) : CloseMod E.stride (D+A) (x-p+P.offset i) := by
    rcases hp with hp | hp
    · have hDA : D ≤ D+A := by omega
      simpa only [add_zero] using (fine_projects E hw hp).mono hDA
    · have hz := (fine_projects E hw hp).sub
        (show CloseMod E.stride A (P.roundShift i) from ⟨0,by simpa using hShift i hi⟩)
      simpa only [add_sub_cancel_right] using hz
  have hUnique {i j p q} (hi : i ∈ J) (hj : j ∈ J) (hp : p ∈ Q) (hq : q ∈ Q)
      (hpi : G i p) (hqj : G j q) : i = j := by
    by_contra hij
    apply hFar i hi j hj hij
    have hz := ((hRed i hi p hpi).sub (hRed j hj q hqj)).add
      (show CloseMod E.stride W (p-q) from ⟨0,by simpa using hs p hp q hq⟩)
    convert hz using 1 <;> ring
  have hCases (p : ℤ) : (∃ i ∈ J, ∃ a b : ℤ,
      ((a=0 ∧ b=0) ∨ (a=P.roundShift i ∧ b=P.roundResidue i)) ∧ Fine E D (x-p+P.offset i) a b) ↔
      ∃ i ∈ J, G i p := by
    constructor
    · rintro ⟨i,hi,a,b,(⟨rfl,rfl⟩|⟨rfl,rfl⟩),hf⟩
      · exact ⟨i,hi,.inl hf⟩
      · exact ⟨i,hi,.inr hf⟩
    · rintro ⟨i,hi,h|h⟩
      · exact ⟨i,hi,0,0,.inl ⟨rfl,rfl⟩,h⟩
      · exact ⟨i,hi,_,_,.inr ⟨rfl,rfl⟩,h⟩
  simp only [hCases]
  by_cases he : ∃ i ∈ J, ∃ p ∈ Q, G i p
  · obtain ⟨i,hi,p,hp,hg⟩ := he
    let X := Q.filter (fun p => Fine E D (x-p+P.offset i) 0 0)
    let Y := Q.filter (fun p => Fine E D (x-p+P.offset i) (P.roundShift i) (P.roundResidue i))
    have inc : (Q.filter fun p => ∃ j ∈ J, G j p) ⊆ X ∪ Y := by
      intro q hq
      obtain ⟨hq, j, hj, hval⟩ := Finset.mem_filter.mp hq
      obtain rfl := hUnique hi hj hp hq hg hval
      exact Finset.mem_union.mpr (hval.elim (fun h => .inl (Finset.mem_filter.mpr ⟨hq,h⟩))
        (fun h => .inr (Finset.mem_filter.mpr ⟨hq,h⟩)))
    have hCard (a b : ℤ) : (Q.filter fun p => Fine E D (x-p+P.offset i) a b).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro u hu v hv
      obtain ⟨hu,hu'⟩ := Finset.mem_filter.mp hu
      obtain ⟨hv,hv'⟩ := Finset.mem_filter.mp hv
      apply fine_same_shift_unique E hm hw hW (hs u hu v hv) (hResidue u hu v hv) (x := x+P.offset i) (a := a) (b := b)
      · simpa only [add_sub_right_comm] using hu'
      · simpa only [add_sub_right_comm] using hv'
    exact (Finset.card_le_card inc).trans ((Finset.card_union_le X Y).trans (add_le_add (hCard 0 0) (hCard _ _)))
  · have hz : (Q.filter fun p => ∃ j ∈ J, G j p) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p h
      obtain ⟨hp,j,hj,hG⟩ := Finset.mem_filter.mp h
      exact he ⟨j,hj,p,hp,hG⟩
    simp [hz]

end StarHeight.DeepExclusion
