module

public import StarHeight.EarlyTranslate
public import StarHeight.ProgramPair

/-! Physical early tests. All comparison windows and the middle test
belong to the suffix, while the input and certificate belong to the prefix. -/

@[expose] public section
namespace StarHeight.EarlyPlan.Program
open OAI.GeneralizedStarHeight LocalMarkers WordIntervals SplitMetadata ObservedInner
open EpisodeTuple EpisodeTerminal EarlyState EarlyEnds DeepStop
open scoped Classical Computability

variable {α W M : Type*} [AddCommGroup W] [Monoid M] [Fintype M] {g K r d N : ℕ}
  (P : Program α W M g K r d N) {f f' : ℤ → α} {s k t b p : ℤ} {a : Key M g}

theorem slot_of_key (h : P.S.hasKey a p) :
    ∃ i, P.layout.position i = p ∧ P.layout.index i = a.j := by
  obtain ⟨i,hi⟩ := Set.mem_toFinset.mp h.choose
  have he := (P.placed i).trans hi
  exact ⟨i,he,P.slot_index (he.symm ▸ h)⟩

theorem key_range (h : P.S.hasKey a p) :
    P.layout.boundary a.j.castSucc ≤ p ∧ p ≤ P.layout.boundary a.j.succ := by
  obtain ⟨i,rfl,hi⟩ := P.slot_of_key h
  have ht := P.layout.interior i
  unfold Interior at ht
  rw [hi] at ht
  have h₀ : (0:ℤ) ≤ 2*(d:ℤ)^2+2*Fintype.card M*d := by positivity
  dsimp only at ht
  omega

theorem key_size (hd : 0 < d) (h : P.S.hasKey a p) : 0 < p ∧ p ≤ P.I := by
  obtain ⟨i,rfl,hi⟩ := P.slot_of_key h
  have ht := P.layout.interior i
  have h₀ : (0:ℤ) < 2*(d:ℤ)^2+2*Fintype.card M*d := by positivity
  have hl := P.layout.sorted (Fin.zero_le (P.layout.index i).castSucc)
  have hr := P.layout.sorted (Fin.le_last (P.layout.index i).succ)
  rw [P.layout.start] at hl
  unfold Interior at ht
  dsimp only at ht
  unfold I
  omega

def Sends (f : ℤ → α) (s k : ℤ) (x : Space M) : Prop :=
  ∃ a, P.S.hasKey a (k-s) ∧ a.input = x ∧
    Prefix P.T P.β a f (fun j => s+P.layout.boundary j)

variable (allow : (ℤ → α) → ℤ → ℤ → Prop)

def Takes (f : ℤ → α) (k b : ℤ) (y : Space M) : Prop :=
  allow f k b ∧ ∃ t a, P.S.hasKey a (k-t) ∧ P.S.accepts P.A f k t ∧
    ¬ P.middle f t ∧ (P.E.evaluate f t).ending = b ∧
    Suffix P.T a f (fun j => t+P.layout.boundary j) (P.F f t).psi ∧
    (P.F f t).tail a.output = y

/-- A bounded test on a word may be formulated for every realization of
that word in a two-sided stream. -/
def send (x : Space M) : Language α :=
  {w | 0 < w.length ∧ w.length ≤ N ∧
    ∀ f s, Realizes w s f → P.Sends f s (s+w.length) x}

def receive (y : Space M) : Language α :=
  {w | (w.length:ℤ) ≤ P.E.scale.restartLength+4*P.E.scale.width ∧
    ∀ f k, Realizes w k f → P.Takes allow f k (k+w.length) y}

theorem sends_congr {x : Space M} (h : P.Sends f s k x) (he : AgreesOn f f' s k) :
    P.Sends f' s k x := by
  obtain ⟨a,ha,hx,hp⟩ := h
  have hr := P.key_range ha
  refine ⟨a,ha,hx,prefix_congr P.T P.β (boundary := fun j => s+P.layout.boundary j) (k := k)
    (fun i j hij => add_le_add_right (P.layout.sorted hij) s) (by omega) ?_ hp⟩
  simpa only [P.layout.start,add_zero] using he

theorem sends_shift {x : Space M} (h : P.Sends f s k x) (z : ℤ) :
    P.Sends (StreamShift.shift f z) (s+z) (k+z) x := by
  obtain ⟨a,ha,hx,hp⟩ := h
  refine ⟨a,by rwa [add_sub_add_right_eq_sub],hx,fun i hi => ?_,hp.certificate⟩
  rw [add_right_comm s z,add_right_comm s z,StreamShift.product]
  exact hp.earlier i hi

theorem send_word (hd : 0 < d) {x : Space M} (h : P.Sends f s k x) :
    piece f s k ∈ P.send x := by
  have hs : 0 < k-s ∧ k-s ≤ P.I := by
    obtain ⟨a,ha,_⟩ := h
    exact P.key_size hd ha
  have hI : P.I ≤ N := P.layout.short
  have hlen := length_piece (f := f) (show s ≤ k by omega)
  refine ⟨by omega,by omega,?_⟩
  intro f' s' hf'
  have hg := P.sends_shift h (s'-s)
  rw [show s+(s'-s)=s' by ring,show k+(s'-s) = s'+(piece f s k).length by omega] at hg
  have hp : Realizes (piece f s k) s' (StreamShift.shift f (s'-s)) := by
    simpa only [piece, show s+(s'-s)=s' by ring] using
      StreamShift.realizes (realizes_segment f s (k-s).toNat) (s'-s)
  exact P.sends_congr hg (hp.agrees hf' List.prefix_rfl)

theorem middle_congr (hc : k ≤ t+P.I) (he : AgreesOn f f' k b)
    (hη : P.E.η f t = P.E.η f' t) (hseed : P.E.seed f (P.E.center t) = P.E.seed f' (P.E.center t))
    (hh : P.E.headFault f t ↔ P.E.headFault f' t) (hr : P.E.evaluate f t = P.E.evaluate f' t)
    (hb : t+P.E.scale.stop ≤ b) :
    P.middle f t ↔ P.middle f' t := by
  have heq (v : ℤ → α) (q : ℤ) (hm : (P.E.evaluate f t).regular = true)
      (hn : P.E.η f t = none) (hv : P.E.seed f (P.E.center t) = some v)
      (hq : (P.E.evaluate f t).disagreement = some q) :
      AgreesOn f v (t+P.I) q ↔ AgreesOn f' v (t+P.I) q := by
    obtain ⟨q',_,hh,_,hd,_⟩ := DeepKeep.unmarked_regular_data hn hv hm
    obtain rfl := Option.some.inj (hd.symm.trans hq)
    have hlt := (Parameters.mismatch_found hh).2
    have hle := (P.geometry.bounds.normalization v t).2
    change P.E.normalize v t ≤ t at hle
    constructor
    · intro h i hi hi'
      exact (he i (hc.trans hi) (by omega)).symm.trans (h i hi hi')
    · intro h i hi hi'
      exact (he i (hc.trans hi) (by omega)).trans (h i hi hi')
  unfold middle Parameters.exceptional
  rw [← hη,← hseed,← hh,← hr]
  constructor
  · rintro ⟨hm,hn,v,q,hv,hq,hlo,hnear,h⟩
    exact ⟨hm,hn,v,q,hv,hq,hlo,hnear,(heq v q hm.1 hn hv hq).mp h⟩
  · rintro ⟨hm,hn,v,q,hv,hq,hlo,hnear,h⟩
    exact ⟨hm,hn,v,q,hv,hq,hlo,hnear,(heq v q hm.1 hn hv hq).mpr h⟩

structure ReadLaw : Prop where
  covariant : P.E.Covariant
  windows : ∀ f t k, k-t ∈ P.S.positions →
    P.S.Window P.A t k (P.E.evaluate f t).ending
  before : ∀ f t, t+P.I ≤ (P.E.evaluate f t).ending
  frame_shift : ∀ f t z, P.F (StreamShift.shift f z) (t+z) = P.F f t
  frame_read : ∀ f f' t k, k-t ∈ P.S.positions → P.S.accepts P.A f k t →
    AgreesOn f f' k (P.E.evaluate f t).ending → P.F f t = P.F f' t
  allow_shift : ∀ f k b z, allow f k b → allow (StreamShift.shift f z) (k+z) (b+z)
  allow_read : ∀ f f' k b, AgreesOn f f' k b → allow f k b → allow f' k b

theorem takes_shift (H : P.ReadLaw allow) {y : Space M}
    (h : P.Takes allow f k b y) (z : ℤ) :
    P.Takes allow (StreamShift.shift f z) (k+z) (b+z) y := by
  obtain ⟨hallow,t,a,ha,hp,hm,hb,hsuf,hy⟩ := h
  refine ⟨H.allow_shift f k b z hallow,t+z,a,by rwa [add_sub_add_right_eq_sub],?_,?_,?_,?_,?_⟩
  · have hcov : (P.S.terminal P.A).Covariant := H.covariant
    exact ((Scheme.chart_shift hcov f t z).accepts ha.choose).mp hp
  · rwa [P.middle_shift H.covariant]
  · rw [P.E.evaluate_translate H.covariant]
    exact congrArg (·+z) hb
  · rw [H.frame_shift]
    refine ⟨fun i hi => ?_,hsuf.hypothetical_eq⟩
    rw [add_right_comm t z,add_right_comm t z,StreamShift.product]
    exact hsuf.later i hi
  · rwa [H.frame_shift]

theorem window_read (hw : P.S.Window P.A t k b) (he : AgreesOn f f' k b)
    (hend : (P.E.evaluate f t).ending = b) (hI : k ≤ t+P.I) :
    P.E.evaluate f t = P.E.evaluate f' t ∧ (P.middle f t ↔ P.middle f' t) := by
  have h₀ : |t-t| ≤ 2*P.S.H := by simp;have := P.S.nonneg;omega
  have hv := hw.visible t h₀
  have h₁ : |t-t| ≤ P.S.H := by simpa using P.S.nonneg
  have hv' := hv.searches t h₀ 0 (by simpa using hw.span)
  rw [add_zero] at hv'
  have hh := (hw.first he h₀).eligibility t h₀
  rw [add_zero] at hh
  have hc := P.S.contact_congr P.A hv hw.span he (by
    intro u hu
    exact hw.local_read f f' he u (hu.trans (by have := P.S.nonneg;omega)))
  have hB : P.E.Bounds := P.geometry.bounds
  have hlen := (P.E.length_bounds hB f t).1
  have hstop : t+P.E.scale.width+P.E.scale.stop ≤ b := by unfold EpisodeEndpoint.Scale.stop;omega
  have hv'' : P.E.Visible t k b :=
    ⟨hv',hv.aux_left t h₁,hv.aux_right t h₁,hw.finish t h₀⟩
  have hread := P.E.evaluate_congr hB hv'' hstop he hh hc
  have hseed : P.E.seed f (P.E.center t) = P.E.seed f' (P.E.center t) :=
    P.E.seed_congr (fun i hi hi' => he i (hv'.2.2.1.trans hi) (hi'.trans_le hv'.2.2.2))
  have hπ := hB.width_pos
  exact ⟨hread,P.middle_congr hI he (P.E.searches.searches_congr hv' he).1 hseed hh hread (by omega)⟩

theorem takes_congr (H : P.ReadLaw allow) {y : Space M}
    (h : P.Takes allow f k b y) (he : AgreesOn f f' k b) :
    P.Takes allow f' k b y := by
  obtain ⟨hallow,t,a,ha,hp,hm,rfl,hsuf,hy⟩ := h
  have hw := H.windows f t k ha.choose
  have hk := P.key_range ha
  have hle := P.layout.sorted (Fin.le_last a.j.succ)
  have hI : k ≤ t+P.I := by unfold I;omega
  obtain ⟨hr,hmid⟩ := P.window_read hw he rfl hI
  have hF := H.frame_read f f' t k ha.choose hp he
  refine ⟨H.allow_read _ _ _ _ he hallow,t,a,ha,?_,mt hmid.mpr hm,by rw [hr],?_,by rwa [←hF]⟩
  · simpa only [add_zero] using ((hw.chart P.geometry he).accepts ha.choose).mp hp
  · rw [←hF]
    apply suffix_congr P.T (boundary := fun j => t+P.layout.boundary j) (k := k)
      (fun i j hij => add_le_add_right (P.layout.sorted hij) t) (by omega) _ hsuf
    exact fun i hi hi' => he i hi (hi'.trans_le (H.before f t))

theorem receive_word (H : P.ReadLaw allow) {y : Space M}
    (h : P.Takes allow f k b y) (hk : k ≤ b) : piece f k b ∈ P.receive allow y := by
  have hlen := length_piece (f := f) hk
  constructor
  · obtain ⟨_,t,a,ha,_,_,rfl,_⟩ := h
    have hpos := (P.key_range ha).1
    have h₀ := P.layout.sorted (Fin.zero_le a.j.castSucc)
    rw [P.layout.start] at h₀
    have hb := (P.E.length_bounds P.geometry.bounds f t).2
    omega
  intro f' k' hf'
  let f₀ := StreamShift.shift f' (k-k')
  have hf₀ : Realizes (piece f k b) k f₀ := by
    simpa only [show k'+(k-k')=k by ring] using StreamShift.realizes hf' (k-k')
  have hsame : StreamShift.shift f₀ (k'-k) = f' := by
    funext i
    simp only [f₀,StreamShift.shift,show i-(k'-k)-(k-k') = i by ring]
  have hag : AgreesOn f f₀ k b := by
    have hr : Realizes (piece f k b) k f := realizes_segment _ _ _
    have hh := hr.agrees hf₀ List.prefix_rfl
    rwa [hlen,add_sub_cancel] at hh
  have hs := P.takes_shift allow H (P.takes_congr allow H h hag) (k'-k)
  rwa [hsame,show k+(k'-k)=k' by ring,show b+(k'-k)=k'+(piece f k b).length by omega] at hs

end StarHeight.EarlyPlan.Program
