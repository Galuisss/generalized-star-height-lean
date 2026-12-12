module

public import StarHeight.Priority
public import StarHeight.Bridges

/-! Translation by independent multiples of the endpoint modulus preserves
the compact four-sum property, including for sums taken modulo that modulus. -/

@[expose] public section
open scoped Classical
open Finset
namespace StarHeight.EpisodeCompetition.Compact
variable {E : Type*} [Fintype E] {K r g : ℕ} (C : Compact E K r)
    (a : E × Priority K r → ℤ)

def place (i : E × Priority K r) : ℤ := C.base i + 2^r * a i
noncomputable def slots := (Set.range (C.place a)).toFinset

theorem residue (i : E × Priority K r) : C.place a i % 2^r = C.base i := by
  rw [place,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (C.pos i).le]
  have hm := C.modulus
  have hp := C.hp
  have := C.bound i
  omega

theorem place_injective : Function.Injective (C.place a) := by
  intro i j he
  exact C.inj (by rw [← C.residue a i, he, C.residue])

theorem separates {x y : ℤ} (hx : x ∈ C.slots a) (hy : y ∈ C.slots a)
    (he : x ≡ y [ZMOD (2:ℤ)^r]) : x = y := by
  rw [slots,Set.mem_toFinset] at hx hy
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  have he' := (C.residue a i).symm.trans (Eq.trans he (C.residue a j))
  exact congrArg _ (C.inj he')

private theorem reduce_sum (s : Multiset ℤ) :
    (s.map (fun x => x % (2:ℤ)^r)).sum ≡ s.sum [ZMOD (2:ℤ)^r] := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons]
    exact Int.ModEq.add (Int.emod_emod _ _) ih

theorem four_mod {s t : Multiset ℤ} (hs : s.card = 4) (ht : t.card = 4)
    (hs' : ∀ z ∈ s, z ∈ C.slots a) (ht' : ∀ z ∈ t, z ∈ C.slots a)
    (he : s.sum ≡ t.sum [ZMOD (2:ℤ)^r]) : s = t := by
  let u (x : ℤ) := x % (2:ℤ)^r
  let v (x : ℤ) := if h : ∃ i, C.base i = x then C.place a h.choose else 0
  have left (x) (hx : x ∈ C.slots a) : v (u x) = x := by
    obtain ⟨i,rfl⟩ := Set.mem_toFinset.mp hx
    have hi : ∃ j, C.base j = C.base i := ⟨i,rfl⟩
    rw [show u (C.place a i) = _ from C.residue _ i]
    unfold v
    rw [dite_eq_left hi,C.inj hi.choose_spec]
  have recode (m : Multiset ℤ) (hm : m.card = 4) (h : ∀ z ∈ m, z ∈ C.slots a) :
      (∀ x ∈ m.map u, x ∈ (Set.range C.base).toFinset) ∧
      (m.map u).sum % (2:ℤ)^r = (m.map u).sum ∧ (m.map u).map v = m := by
    have hsub : ∀ x ∈ m.map u, x ∈ (Set.range C.base).toFinset := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hx
      obtain ⟨i,rfl⟩ := Set.mem_toFinset.mp (h z hz)
      exact Set.mem_toFinset.mpr ⟨i,(C.residue _ _).symm⟩
    refine ⟨hsub,Int.emod_eq_of_lt ?_ ?_,?_⟩
    · apply Multiset.sum_nonneg
      intro x hx
      obtain ⟨i,rfl⟩ := Set.mem_toFinset.mp (hsub x hx)
      exact (C.pos i).le
    · have hx := (m.map u).sum_le_card_nsmul C.h₀ (by
        intro x hx
        obtain ⟨i,rfl⟩ := Set.mem_toFinset.mp (hsub x hx)
        exact (C.bound i).le)
      rw [Multiset.card_map,hm] at hx
      have hm := C.modulus
      have hp := C.hp
      norm_num [nsmul_eq_mul] at hx
      omega
    · rw [Multiset.map_map]
      exact (Multiset.map_congr (g := id) rfl fun x hx => left x (h x hx)).trans (Multiset.map_id _)
  obtain ⟨hsu,hsr,hsv⟩ := recode _ hs hs'
  obtain ⟨htu,htr,htv⟩ := recode _ ht ht'
  have hmod : (s.map u).sum ≡ (t.map u).sum [ZMOD (2:ℤ)^r] :=
    (reduce_sum _).trans (he.trans (reduce_sum _).symm)
  have h := C.unique _ _ (by simpa) (by simpa) hsu htu (hsr.symm.trans (Eq.trans hmod htr))
  exact hsv.symm.trans ((congrArg (Multiset.map v) h).trans htv)

theorem placed_four : FourSumUnique (C.slots a) :=
  fun _ _ hs ht hs' ht' he => C.four_mod a hs ht hs' ht' (he ▸ Int.ModEq.refl _)

def translate (j : E → Fin g) (width : ℕ) (p : E × Priority K r) : ℤ :=
  (2 * ((j p.1).val : ℤ) + 1) * width

def endpoint (r width : ℕ) (i : Fin (g+1)) : ℤ := 2 * i.val * ((2:ℤ)^r * width)

theorem group_gaps (j : E → Fin g) (width : ℕ)
    (i : E × Priority K r) :
    endpoint r width (j i.1).castSucc + (2:ℤ)^r * width ≤ C.place (translate j width) i ∧
      C.place (translate j width) i + ((2:ℤ)^r * width - C.h₀) ≤ endpoint r width (j i.1).succ := by
  have h1 := C.pos i
  have h2 := C.bound i
  simp only [endpoint,place,translate,Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one]
  constructor <;> linarith


theorem double_difference {x y z w x' y' z' w' : ℤ}
    (hx : x ∈ C.slots a) (hy : y ∈ C.slots a) (hz : z ∈ C.slots a) (hw : w ∈ C.slots a)
    (hx' : x' ∈ C.slots a) (hy' : y' ∈ C.slots a) (hz' : z' ∈ C.slots a) (hw' : w' ∈ C.slots a)
    (he : x-y+(z-w) ≡ x'-y'+(z'-w') [ZMOD (2:ℤ)^r]) :
    x-y+(z-w) = x'-y'+(z'-w') := by
  have h := C.four_mod a (s := {x,z,y',w'}) (t := {x',z',y,w})
    (by simp) (by simp) (by simp [hx,hz,hy',hw']) (by simp [hx',hz',hy,hw]) (by
      simp
      convert he.add_right (y+w+y'+w') using 1 <;> ring)
  have hh := congrArg Multiset.sum h
  simp at hh
  omega

def edges (g r width : ℕ) (i : Fin (g+1)) : ℤ :=
  endpoint r width i + if i.val = g then endpoint r width (Fin.last g) else 0

theorem edges_sorted (g r width : ℕ) : Monotone (edges g r width) := by
  intro i j h
  have hle : (i.val:ℤ) ≤ j.val := by exact_mod_cast h
  have hh : endpoint r width i ≤ endpoint r width j :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have hlast : 0 ≤ endpoint r width (Fin.last g) := by unfold endpoint;positivity
  unfold edges
  split_ifs <;> omega

theorem initial (g r width : ℕ) : edges g r width 0 = 0 := by
  by_cases hg : g = 0
  · simp [edges,endpoint,hg]
  · simp [edges,endpoint,Ne.symm hg]

theorem room (j : E → Fin g) {width : ℕ}
    (hw : C.h₀ ≤ (2:ℤ)^r * width) (i : E × Priority K r) :
    0 < C.place (translate j width) i ∧
      2*C.place (translate j width) i < edges g r width (Fin.last g) := by
  have h := C.group_gaps j width i
  have hp := C.pos i
  have hm := C.bound i
  have hle : endpoint r width (j i.1).succ ≤ endpoint r width (Fin.last g) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : ((j i.1).succ.val:ℤ) ≤ (Fin.last g).val := by exact_mod_cast Fin.le_last _
    omega
  have hn : 0 ≤ endpoint r width (j i.1).castSucc := by unfold endpoint;positivity
  have hl : C.place (translate j width) i < endpoint r width (j i.1).succ := by
    simp only [place,translate,endpoint,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    linarith
  rw [edges,ite_eq_left (Fin.val_last _)]
  omega

theorem exists_layout (j : E → Fin g) (d m : ℕ) :
    ∃ width : ℕ, C.h₀ ≤ (2:ℤ)^r * width ∧
      ∀ N : ℕ, edges g r width (Fin.last g) + (d:ℤ)^2 ≤ N → 0 < N →
      (∀ p, 0 < p → p < d → p * m.factorial ∣ N) →
      ∃ L : Record.Layout (E × Priority K r) g d N m,
        L.index = (fun i => j i.1) ∧ L.position = C.place (translate j width) ∧
        L.boundary = edges g r width := by
  let e := 2 * (d:ℤ)^2 + 2 * m * d
  let width := (C.h₀+e).toNat
  have he : 0 ≤ e := by dsimp [e];positivity
  have hw : C.h₀ + e ≤ (2:ℤ)^r * width := by
    have hpow : (1:ℤ) ≤ 2^r := one_le_pow₀ (by decide)
    exact le_trans (show C.h₀ + e ≤ (width:ℤ) by unfold width; omega)
      (le_mul_of_one_le_left (by positivity) hpow)
  have hc := C.hp
  have hwidth : C.h₀ ≤ (2:ℤ)^r * width := by omega
  refine ⟨width,hwidth,fun N hn hp hdiv => ⟨⟨fun i => j i.1,C.place (translate j width),
    edges g r width,edges_sorted ..,initial ..,by nlinarith [sq_nonneg (d:ℤ)],?_,?_,hp,hdiv⟩,
    rfl,rfl,rfl⟩⟩
  · intro i
    have h := C.group_gaps j width i
    have hi : (j i.1).castSucc.val ≠ g := Nat.ne_of_lt (j i.1).isLt
    have hlast : 0 ≤ endpoint r width (Fin.last g) := by unfold endpoint;positivity
    change edges g r width _ + e ≤ _ ∧ _ + e ≤ edges g r width _
    rw [edges,ite_eq_right hi,edges]
    split <;> omega
  · intro p q
    have h := C.room j hwidth p
    have h' := C.room j hwidth q
    rw [← le_sub_iff_add_le',abs_le]
    omega

end StarHeight.EpisodeCompetition.Compact
