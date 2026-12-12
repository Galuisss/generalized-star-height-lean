module

public import StarHeight.Basic

/-! Splitting a prefix code at returns to a distinguished class. -/

@[expose] public section

open scoped Computability
open OAI.GeneralizedStarHeight.EpisodeAlgebra
namespace StarHeight

variable {α : Type*} {D B : Language α}

theorem IsPrefixCode.subset (h : IsPrefixCode D) (hb : B ≤ D) : IsPrefixCode B :=
  ⟨fun hh => h.nonempty (hb hh),fun hu hv => h.prefix_free (hb hu) (hb hv)⟩

theorem mem_star_append {a b : List α} (ha : a ∈ D∗) (hb : b ∈ D∗) : a ++ b ∈ D∗ :=
  (kstar_mul_kstar D) ▸ Language.append_mem_mul ha hb

theorem mem_star_single {a : List α} (ha : a ∈ D) : a ∈ D∗ :=
  (le_kstar : D ≤ D∗) ha

theorem star_union (A B : Language α) : (A+B)∗ = (A∗ * B)∗ * A∗ := by
  apply le_antisymm
  · apply kstar_le_of_mul_le_left
    · exact le_trans one_le_kstar (le_mul_of_one_le_left' one_le_kstar)
    rw [mul_add, mul_assoc _ _ B, mul_assoc _ _ A]
    apply sup_le
    · exact mul_le_mul' le_rfl kstar_mul_le_kstar
    · exact (kstar_mul_le_kstar : (A∗ * B)∗ * (A∗ * B) ≤ (A∗ * B)∗).trans
        (le_mul_of_one_le_right' one_le_kstar)
  · have ha : A∗ ≤ (A+B)∗ := kstar_mono le_sup_left
    have hb : B ≤ A+B := le_sup_right
    have h : A∗ * B ≤ (A+B)∗ :=
      (mul_le_mul' ha hb).trans kstar_mul_le_kstar
    exact (mul_le_mul' ((kstar_mono h).trans_eq (kstar_idem _)) ha).trans_eq (kstar_mul_kstar _)

theorem union_diff (h : B ≤ D) : (D - B) + B = D := by
  ext w
  rw [Language.mem_add,Language.mem_sub]
  exact ⟨fun hu => hu.elim And.left (fun hb => h hb),
    fun hd => (em (w ∈ B)).elim Or.inr fun hb => Or.inl ⟨hd,hb⟩⟩

theorem returns_star (h : B ≤ D) : ((D - B)∗ * B)∗ = 1 + D∗ * B := by
  have he := star_union (D-B) B
  rw [union_diff h] at he
  rw [he,mul_assoc,Language.one_add_kstar_mul_self_eq_kstar]

theorem IsPrefixCode.star_difference (hd : IsPrefixCode D) (hb : B ≤ D) :
    (D-B)∗ = D∗ ⊓ (D∗ * B * D∗)ᶜ := by
  have hsub : D-B ≤ D := fun _ h => h.1
  ext w
  constructor
  · rintro ⟨es,rfl,he⟩
    have ha : AllIn D es := fun e h => hsub (he e h)
    refine ⟨Language.join_mem_kstar ha,?_⟩
    rintro ⟨_,⟨_,⟨as,rfl,has⟩,b,hb',rfl⟩,_,⟨cs,rfl,hcs⟩,heq⟩
    have hall : AllIn D (as ++ b :: cs) := AllIn.append has (by
      intro e h
      rcases List.mem_cons.mp h with rfl|h
      · exact hb hb'
      · exact hcs e h)
    have he' := flatten_injective hd.toOAI hall ha (by simpa using heq)
    exact (he b (he' ▸ (show b ∈ as ++ b :: cs by simp))).2 hb'
  · rintro ⟨⟨es,rfl,he⟩,hno⟩
    refine Language.join_mem_kstar fun e hm => ⟨he e hm,?_⟩
    intro h
    obtain ⟨as,cs,rfl⟩ := List.append_of_mem hm
    have ha := Language.join_mem_kstar (l := D) (L := as) fun a ha => he a (by simp [ha])
    have hc := Language.join_mem_kstar (l := D) (L := cs) fun c hc => he c (by simp [hc])
    exact hno (Language.mem_mul.mpr ⟨_,Language.append_mem_mul ha h,_,hc,by simp⟩)

theorem IsPrefixCode.returns (hd : IsPrefixCode D) (hb : B ≤ D) :
    IsPrefixCode ((D-B)∗ * B) := by
  constructor
  · rintro ⟨_,_,b,hb',he⟩
    exact hd.nonempty ((List.append_eq_nil_iff.mp he).2 ▸ hb hb')
  rintro _ _ ⟨_,⟨as,rfl,ha⟩,b,hb',rfl⟩ ⟨_,⟨cs,rfl,hc⟩,d,hd',rfl⟩ h
  have full {s : List (List α)} {e : List α} (hs : AllIn (D-B) s) (he : e ∈ B) :
      AllIn D (s ++ [e]) := by
    apply AllIn.append (hs.mono (show D-B ≤ D from fun _ h => h.1))
    simpa [AllIn] using (show e ∈ D from hb he)
  have hp := flatten_prefix hd.toOAI (full ha hb') (full hc hd') (by simpa using h)
  obtain ⟨l,hl⟩ := hp
  have hl0 : l = [] := by
    by_contra hn
    cases l using List.reverseRecOn with
    | nil => exact (hn rfl).elim
    | append_singleton l' x =>
      rw [← List.append_assoc] at hl
      have hcs := (List.append_inj_left' hl (by simp))
      have hm : b ∈ cs := hcs ▸ (show b ∈ (as ++ [b]) ++ l' by simp)
      exact (hc b hm).2 hb'
  subst l
  simpa using congrArg List.flatten hl

theorem starFree_difference (hd : IsPrefixCode D) (hb : B ≤ D) (hd' : AtMost 0 D∗)
    (hb' : AtMost 0 B) : AtMost 0 (D-B)∗ := by
  rw [hd.star_difference hb]
  exact hd'.inf ((hd'.mul hb').mul hd').compl

end StarHeight
