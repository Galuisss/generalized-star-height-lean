module

public import StarHeight.Schedule

/-! Shared normal form for arbitrary regular languages away from long powers.
The period bound is chosen before the exponent. -/

@[expose] public section
open scoped Computability
open OAI.GeneralizedStarHeight EpisodeAlgebra PeriodicTemplates

namespace StarHeight
variable {α : Type*} {E : Language α} {d k : ℕ}

def shortPowers (α : Type*) (d k : ℕ) : Language α :=
  (fun c => wordPower c k) '' {c : List α | 0 < c.length ∧ c.length ≤ d}

def avoidsPowers (α : Type*) (d k : ℕ) : Language α :=
  (⊤ * shortPowers α d k * ⊤)ᶜ

theorem avoidsPowers_form [Finite α] (d k : ℕ) : SharedForm (avoidsPowers α d k) := by
  have ht : SharedForm (⊤ : Language α) := by
    simpa using (Generated.compl (C := SharedBase)
      (Generated.finite (show FinLang (⊥ : Language α) from fin_zero)))
  have hs : FinLang (shortPowers α d k) :=
    ((List.finite_length_le α d).subset (fun _ h => h.2)).image _
  exact ((ht.mul (.finite hs)).mul ht).compl

theorem avoidsPowers_infix {w v : List α} (hw : w ∈ avoidsPowers α d k)
    (h : v <:+: w) : v ∈ avoidsPowers α d k := by
  obtain ⟨a,b,rfl⟩ := h
  rintro ⟨_,⟨x,_,y,hy,rfl⟩,z,_,rfl⟩
  exact hw (Language.mem_mul.mpr ⟨_,Language.mem_mul.mpr
    ⟨a ++ x,Set.mem_univ _,y,hy,rfl⟩,z ++ b,Set.mem_univ _,by simp⟩)

theorem PeriodicCover.bounded (h : PeriodicCover d E) (k : ℕ) :
    ∃ n : ℕ, E ⊓ avoidsPowers α d k ≤ short n := by
  obtain ⟨N,t,h⟩ := h
  refine ⟨N + k*d + (d+t),?_⟩
  intro w hw
  change w.length ≤ _
  obtain ⟨he,hx⟩ := Language.mem_inf.mp hw
  rcases h w he with hs | ⟨f,v,p,hf,hl,hp,hpd,hper,ha⟩
  · omega
  obtain ⟨a,c,b,hal,hc,hb,q,rfl⟩ := decompose_middle hf hl hp hper ha
  have hq : q < k := by
    by_contra! hle
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [wordPower_add] at hx
    exact hx (Language.mem_mul.mpr ⟨_,Language.mem_mul.mpr
      ⟨a,Set.mem_univ _,_,⟨c,by simp [hc,hp,hpd],rfl⟩,rfl⟩,
      wordPower c j ++ b,Set.mem_univ _,by simp⟩)
  have hlen (j : ℕ) : (wordPower c j).length = j * p := by
    induction j with
    | zero => simp
    | succ q ih => simp [wordPower_add, ih, hc, Nat.succ_mul]
  rw [List.length_append,List.length_append,hal,hlen]
  have := Nat.mul_le_mul hq.le hpd
  omega

theorem bounded_cover (hcode : PrefixCode E) (he : PeriodicCover d E)
    (hr : PeriodicCover d (remainder E)) (k : ℕ) :
    ∃ n m, avoidsPowers α d k ≤ (E ⊓ short n)∗ * short m := by
  obtain ⟨n,hn⟩ := he.bounded k
  obtain ⟨m,hm⟩ := hr.bounded k
  refine ⟨n,m,?_⟩
  intro w hw
  obtain ⟨es,r,hes,hr,rfl⟩ := factor_remainder hcode.1 w
  refine Language.mem_mul.mpr ⟨_, Language.join_mem_kstar (L := es) ?_, r,
    hm ⟨hr,avoidsPowers_infix hw ⟨es.flatten,[],by simp⟩⟩, rfl⟩
  intro e h
  have he := hes e h
  refine ⟨he,hn ⟨he,avoidsPowers_infix hw ?_⟩⟩
  obtain ⟨l,s,rfl⟩ := List.append_of_mem h
  exact ⟨l.flatten,s.flatten ++ r,by simp⟩

theorem sharedForm_avoidsPowers [Finite α] (L : Language α) (hL : L.IsRegular) :
    ∃ d : ℕ, ∀ k : ℕ, SharedForm (avoidsPowers α d k ⊓ L) := by
  cases isEmpty_or_nonempty α with
  | inl he =>
    refine ⟨1,fun _ => .finite ((Set.finite_singleton ([] : List α)).subset ?_)⟩
    intro w _
    cases w with
    | nil => rfl
    | cons a _ => exact isEmptyElim a
  | inr ha =>
    obtain ⟨M,hm,hf,T,F,hT⟩ := FiniteRecognition.of_regular hL
    obtain ⟨E,⟨c⟩,d,he,hr⟩ := periodic_schedule T
    refine ⟨d,fun k => ?_⟩
    obtain ⟨n,m,h⟩ := bounded_cover c.code he hr k
    have eq : L = ({w | T (FreeMonoid.ofList w) ∈ F} : Language α) := Language.ext hT
    rw [eq]
    exact (c.trim n).restrict (avoidsPowers_form _ _) _ (List.finite_length_le α m) h F

theorem height_two_avoidsPowers [Finite α] (L : Language α) (hL : L.IsRegular) :
    ∃ d : ℕ, ∀ k : ℕ, AtMost 2 (avoidsPowers α d k ⊓ L) := by
  obtain ⟨d,h⟩ := sharedForm_avoidsPowers L hL
  exact ⟨d,fun k => NormalForm.height_two (SharedForm.normal (h k))⟩

end StarHeight
