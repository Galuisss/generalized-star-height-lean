module

public import StarHeight.OverrunState

/-! Decoding the first tail when no padding block intervenes. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program.Path
open OAI.GeneralizedStarHeight LocalMarkers WordIntervals
open EpisodeTerminal EpisodeTerminal.Parameters EpisodeEndpoint EarlyState
open DeepStop DeepHead DeepCross DeepTracking
open scoped Classical

variable {α W M X : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N h : ℕ}
  {P : Program α W M g K r d N} {B : Mail α W M X g K r d N h P}
  {m : Message M X g K r h} {f v : ℤ → α} {s a e t q k b : ℤ} {x : Space M}
  (R : P.Path B m f v s a e x)

include R

theorem initial_contact_use {l : ℤ} (hc : P.S.contact P.A f s = some (l,t))
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q)
    (hplain : m.row ≠ .marked → P.E.scale.upper ((q-P.E.normalize v s)%P.E.scale.modulus) ≤
      q-P.E.normalize v s)
    (hmarked : m.row = .marked → P.E.scale.restartLength-19*P.E.scale.width ≤ q-P.pivot f v s) :
    (P.E.evaluate f s).regular = false ∨ MarkedException P.E f s t := by
  have hh := R.sender.good_head
  by_cases hm : m.row = .marked
  · have hco : P.contactOrigin f s = some t := by rw [contactOrigin,hc];rfl
    have htη : P.E.η f t ≠ none := by
      intro ht
      rw [R.row,hco,data_unmarked _ ht] at hm
      contradiction
    have hskip : SkippedAt P.E f s := Boundaries.next_skipped P.geometry.bounds P.long
      R.actual.parsed R.start R.before
    rcases hskip with h|h
    · exact .inl h
    obtain ⟨q',_,h',_,hd,_⟩ := DeepKeep.unmarked_regular_data R.sender.no_marker R.sender.seed h.1
    obtain rfl := MarkerSearch.firstAfter_unique hq (mismatch_found h').1
    have hhead := (P.contactOrigin_spec hco).1
    have hbase := P.contact_base R.sender hc
    exact .inr ⟨h,hh,R.sender.no_marker,htη,q,hd,by
      rw [P.headBase_at_fault hhead,←hbase];exact hmarked hm⟩
  exact .inl (P.late_restart R.sender.no_marker R.sender.seed hq (hplain hm))

theorem point_le_end (h : P.run.next f s = b) : P.point f v s ≤ b := by
  have hh : P.pivot f v s ≤ s+P.E.scale.width :=
    (sender_base_range P.geometry.bounds R.sender).2
  have hlen := (P.E.length_bounds P.geometry.bounds f s).1
  have hB : P.E.Bounds := P.geometry.bounds
  have hπ := hB.width_pos
  have := R.windows.size
  change (P.E.evaluate f s).ending = b at h
  unfold point
  omega

theorem initial_contact {l : ℤ} (hc : P.S.contact P.A f s = some (l,t))
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q)
    (hK : MarkerSearch.FirstAfter {i | f i ≠ v i} k q)
    (huse : (P.E.evaluate f s).regular = false ∨ MarkedException P.E f s t)
    (he : P.run.next f s = b) (hqend : q < b)
    (hend : b = tailEnd P.E.scale (P.pivot f v s) q)
    (hcen : P.E.center t ≤ q) (haux : ∀ y, P.E.η f t = some y → y+P.E.auxiliary ≤ q)
    (ha : AgreesOn f v (P.point f v s) k) :
    P.run.state f e x b = P.deliver B m f v k (P.pivot f v s) b .tail := by
  have hco : P.contactOrigin f s = some t := by rw [contactOrigin,hc];rfl
  have hh := R.sender.good_head
  have hhead := (P.contactOrigin_spec hco).1
  have hne : m.row ≠ .plain := fun he => by rw [R.plain.mp he] at hc;contradiction
  have hne' : ¬P.S.eligible P.A f s := huse.elim (fun hr => P.restart_ineligible hr hh)
    (P.marked_ineligible hc)
  obtain ⟨hf,ht⟩ := R.contacts.front f s l t hc hh huse
  have hcst := P.contact_state B R.dispatch R.start R.clear (R.actual.frame _ R.start R.before)
    hc hne' hf ht
  rw [he] at hcst
  have hte : (P.E.evaluate f t).ending = b := (P.contactOrigin_end hh hco huse).trans he
  have hbase := P.contact_base R.sender hc
  have ⟨hv,hd⟩ := P.contact_disagrees R.sender hc hq hcen haux
  have hq' : mismatch f v k b = some q :=
    MarkerSearch.search_some.mpr ⟨hK,by omega⟩
  have hu := R.point_le_end he
  rw [hcst,R.contacts.tail f t hhead]
  simp only [hv,hd,hte,←hbase,deliver,endShear,lateTerm,hq',hne,ite_false,add_zero,
    P.tailProduct_eq ha hu]
  by_cases h : q-P.pivot f v s < P.E.scale.stop
  · have hb : b=q+15*P.E.scale.width := by rw [hend,tailEnd,ite_eq_left h]
    simp [h,hb,hne]
  · simp [h]

theorem initial_plain (hc : P.S.contact P.A f s = none)
    (hq : MarkerSearch.FirstAfter {i | f i ≠ v i} (P.E.center s) q)
    (hK : MarkerSearch.FirstAfter {i | f i ≠ v i} k q)
    (hl : P.E.scale.upper ((q-P.pivot f v s)%P.E.scale.modulus) ≤ q-P.pivot f v s)
    (he : P.run.next f s = b) (_hqend : q < b)
    (hend : b = tailEnd P.E.scale (P.pivot f v s) q)
    (ha : AgreesOn f v (P.point f v s) k) :
    P.run.state f e x b = P.deliver B m f v k (P.pivot f v s) b .tail := by
  have hB : P.E.Bounds := P.geometry.bounds
  have hbase := (P.plain_pivot R.sender hc).1
  have hrow := R.plain.mpr hc
  have hr := P.late_restart R.sender.no_marker R.sender.seed hq (by rwa [←hbase])
  have hle := R.point_le_end he
  have h₀ := (R.windows.center s).1.trans R.margin
  have hst := P.plain_state B R.dispatch R.start R.clear (R.actual.plain _ R.start R.before)
    hr R.sender.good_head hc h₀ (by rwa [he])
  rw [he] at hst
  rw [hst,deliver,P.tailProduct_eq ha hle]
  have hzero : P.endShear B m f v k (P.pivot f v s) b .tail = 0 := by
    unfold endShear
    cases mismatch f v k b <;> simp [hrow]
  have hident (y : Space M) : shear 0 y = y := by simp
  rw [hzero,hident]
  congr 1
  by_cases hu : q-P.pivot f v s < P.E.scale.stop
  · have hcert := R.advanced 0 q hq hc (by simpa using And.intro hl hu)
    simp only [Nat.cast_zero,zero_mul,add_zero] at hcert
    exact (P.immediate B R.contacts R.sender hc hrow hcert _ R.dispatch.2.1
      (fun i hi hi' => agrees_before_first hq _ (R.margin.trans hi) hi') R.early hK
      (by rw [hend,tailEnd,ite_eq_left hu]) R.windows.size hl hu).symm
  have hnorm : AgreesOn f v (P.E.center s) (P.E.normalize v s+P.E.scale.stop) := by
    rw [←hbase]
    exact fun i hi hi' => agrees_before_first hq _ hi (by omega)
  rw [P.off_band B hK (fun h => hu h.2),localTerm,
    P.S.zero_correction _ _ _ _ _ (P.restart_ineligible hr R.sender.good_head) hc
      (P.initial_no_pair R.sender hc hr hnorm)]

end StarHeight.EarlyPlan.Program.Path
