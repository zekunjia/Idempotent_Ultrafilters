module

public import Idempotent_Ultrafilters.MassLedgerSpaceRaw
public import Idempotent_Ultrafilters.MassSeedPrices
public import Idempotent_Ultrafilters.MassLedgerData

/-! # Ground-coded clopen marginals give a joint event law -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Filter
open scoped Classical Topology

variable {N : Set V}

set_option synthInstance.maxSize 512

variable {B E : V} {μ : ProbabilityMeasure (Signals N B)}

noncomputable def signals (N : Set V) (B x : V) : Signals N B
  | .inl n => Decidable.decide (nat n ∈ x)
  | .inr (g,t) => Decidable.decide (ZFSet.pair g.val t.val ∈ x)

/-- Only strict rational comparisons on clopens are coded. The law
itself need not be an element of the transitive model. -/
def Ground (N : Set V) (B : V) (μ : ProbabilityMeasure (Signals N B)) : Prop :=
  ∃ L ∈ N, ∀ A : Set (Signals N B), IsClopen A → ∀ i j : ℕ,
    ZFSet.pair (ZFSet.sep (fun x => signals N B x ∈ A) (world N B))
      (ZFSet.pair (nat i) (nat j)) ∈ L ↔ frac i j < μ.toMeasure.real A

namespace Ground

private abbrev Index (N : Set V) (B : V) := ℕ ⊕ Member (masks N) × Member B

private noncomputable def key : Index N B → V
  | .inl n => nat n
  | .inr (g,t) => ZFSet.pair g.val t.val

private theorem key_inj : Function.Injective (key (N := N) (B := B)) := by
  rintro (i | ⟨g,t⟩) (j | ⟨k,u⟩) e <;> simp only [key] at e
  · exact congrArg Sum.inl (nat_inj e)
  · exact False.elim (pair_not_omega k.val u.val (e ▸ nat_mem_omega i))
  · exact False.elim (pair_not_omega g.val t.val (e.symm ▸ nat_mem_omega j))
  · obtain ⟨a,b⟩ := ZFSet.pair_inj.mp e
    exact congrArg Sum.inr (Prod.ext (Subtype.ext a) (Subtype.ext b))

private theorem key_mem (j : Index N B) : key j ∈ coords N B := by
  rcases j with n | ⟨g,t⟩
  · exact nat_coords N B n
  · exact pair_coords g.property t.property

private theorem read_key (j : Index N B) (x : V) :
    signals N B x j = true ↔ key j ∈ x := by
  rcases j with n | ⟨g,t⟩ <;> simp only [signals,key,decide_eq_true_eq]

/-- The true coordinates of a finite word form an internal assignment.
Hence the internal points meet every nonempty clopen. -/
theorem dense (h : TransitiveZF N) (mb : B ∈ N) {A : Set (Signals N B)}
    (ha : IsClopen A) (ne : A.Nonempty) : ∃ x ∈ world N B, signals N B x ∈ A := by
  obtain ⟨J,S,_,rfl⟩ := (mem_measurableCylinders _).mp (Law.Cube.clopen_cylinder ha)
  obtain ⟨y,hy⟩ := ne
  let I := {j : Index N B | j ∈ J ∧ y j = true}
  have fi : I.Finite := J.finite_toSet.subset (fun _ a => a.1)
  have sub : ∀ z ∈ key '' I, z ∈ coords N B := by
    rintro _ ⟨j,_,rfl⟩
    exact key_mem j
  obtain ⟨x,mx,eq⟩ := finite_collection h (fi.image key)
    (fun z hz => h.transitive (coords_mem h mb) (sub z hz))
  refine ⟨x,mem_internalPower.mpr ⟨mx,fun z hz => sub z ((eq z).mp hz)⟩,?_⟩
  have same : J.restrict (signals N B x) = J.restrict y := by
    funext j
    apply Bool.eq_iff_iff.mpr
    change signals N B x j.val = true ↔ y j.val = true
    rw [read_key,eq,key_inj.mem_set_image]
    exact and_iff_right j.property
  change J.restrict (signals N B x) ∈ S
  rw [same]
  exact hy

private def source (A : Set (Signals N B)) : V :=
  ZFSet.sep (fun x => signals N B x ∈ A) (world N B)

private theorem active_clopen (h : TransitiveZF N) (mb : B ∈ N)
    (he : E ∈ active N B B) : ∃ A : Set (Signals N B), IsClopen A ∧ source A = E := by
  obtain ⟨F,sf,fin,dep⟩ := finite_support h (coords_mem h mb) he
  have : Finite (Member F) := fin.to_subtype
  have label (j : Member F) : ∃ i : Index N B, key i = j.val := by
    rcases mem_coords.mp (ZFSet.mem_inter.mp (sf j.property)).1 with
      ⟨n,e⟩ | ⟨g,hg,t,ht,e⟩
    · exact ⟨.inl n,e⟩
    · exact ⟨.inr (⟨g,hg⟩,⟨t,ht⟩),e.symm⟩
  choose p kp using label
  let view (y : Signals N B) (j : Member F) := y (p j)
  let C := {u : Member F → Bool | ∃ y ∈ E, ∀ j, u j = true ↔ j.val ∈ y}
  refine ⟨view ⁻¹' C,(isClopen_discrete C).preimage (continuous_pi fun _ => continuous_apply _),?_⟩
  ext x
  have bit (j : Member F) : signals N B x (p j) = true ↔ j.val ∈ x := by rw [read_key,kp]
  have sub := (active_alg h mb mb).sub _ he
  rw [source,ZFSet.mem_sep]
  constructor
  · rintro ⟨hx,y,hy,e⟩
    refine (dep x hx y (sub hy) ?_).mpr hy
    ext a
    rw [ZFSet.mem_inter,ZFSet.mem_inter]
    exact and_congr_left fun m => (bit ⟨a,m⟩).symm.trans (e ⟨a,m⟩)
  · exact fun hx => ⟨sub hx,x,hx,bit⟩

private theorem prices (g : Ground N B μ) (h : TransitiveZF N) (mb : B ∈ N) :
    ∃ w, Prices N (world N B) (active N B B) w ∧
      ∀ A : Set (Signals N B), IsClopen A → w (source A) = μ.toMeasure.real A := by
  obtain ⟨L,ml,code⟩ := g
  have eq (A : Set (Signals N B)) (ha : IsClopen A) :
      readWeight L (source A) = μ.toMeasure.real A :=
    readWeight_eq ⟨measureReal_nonneg,
      (measureReal_mono (subset_univ A)).trans_eq probReal_univ⟩ (code A ha)
  refine ⟨readWeight L,⟨readWeight_internal h ml,fun A _ => readWeight_bounds L A,?_,?_⟩,eq⟩
  · have full : source (univ : Set (Signals N B)) = world N B := by
      ext; simp [source]
    rw [← full,eq _ isClopen_univ,probReal_univ]
  · intro E he F hf dis
    obtain ⟨A,ha,rfl⟩ := active_clopen h mb he
    obtain ⟨C,hc,rfl⟩ := active_clopen h mb hf
    have union : source A ∪ source C = source (A ∪ C) := by
      ext; simp [source,and_or_left]
    have dj : Disjoint A C := by
      apply disjoint_left.mpr
      intro y ay cy
      obtain ⟨x,hx,ax,cx⟩ := dense h mb (ha.inter hc) ⟨y,ay,cy⟩
      exact dis x (ZFSet.mem_sep.mpr ⟨hx,ax⟩) (ZFSet.mem_sep.mpr ⟨hx,cx⟩)
    rw [union,eq _ (ha.union hc),eq _ ha,eq _ hc,measureReal_union dj (Law.Cube.measurable hc)]

/-- Any probability measure with a ground code for its cylinder prices
is the exact marginal of a joint realization on all stream events. -/
theorem present (g : Ground N B μ) (h : TransitiveZF N) (hc : InternalChoice N)
    (hm : N.Countable) (mb : B ∈ N) :
    ∃ (w : V → ℝ) (hw : Charge N (world N B) w),
      ∃ z : Realization (⟨h,hc,B,mb,w,hw⟩ : Model N), z.law.map z.raw = μ := by
  obtain ⟨p,hp,price⟩ := g.prices h mb
  obtain ⟨w,hw,agree⟩ := hp.extend h hc (active_alg h mb mb)
  let d : Model N := ⟨h,hc,B,mb,w,hw⟩
  let z := d.realize hm
  refine ⟨w,hw,z,?_⟩
  apply Law.Cube.ext
  intro A ha
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have same : d.raw = signals N B := by
    funext x j
    rcases j with n | ⟨a,b⟩ <;> rfl
  have a := d.raw_active A ha
  have b := z.raw_price A ha
  rw [same] at a b
  exact b.trans ((agree _ a).trans (price A ha))

end Ground

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
