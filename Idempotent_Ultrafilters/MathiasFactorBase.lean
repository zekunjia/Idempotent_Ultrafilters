module

public import Idempotent_Ultrafilters.MathiasCollapse
public import Idempotent_Ultrafilters.RawQuotient

/-! # Locating a Mathias generic by its path and factoring a bounded stage -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Mathias

/-- Once a transitive model contains the ground and the Mathias real
it contains the entire set of labels of the Mathias generic. -/
theorem labels_of_path (h : TransitiveZF M) (hn : TransitiveZF N) (hs : M ⊆ N)
    {H : Set (Condition M)} (hh : (site h).GroundGeneric H) (hy : path H ∈ reals N) :
    (site h).labels H ∈ N := by
  have test : Definable N (fun v : Env 1 =>
      ∃ s ∈ reals N, ∃ A ∈ reals N, ZFSet.pair (real s) (real A) = v 0 ∧
        s ⊆ path H ∧ path H ⊆ s ∪ A) := by
    apply exReal hn
    apply exReal hn
    have s := ((first N 1).toReal hn).weaken
    have A := (first N 2).toReal hn
    have Y : RealTerm N (fun _ : Env 3 => path H) := Term.param hy
    exact ((s.pair A hn).eq (first N 0).weaken.weaken).and
      ((subsetReal hn s Y).and (subsetReal hn Y (Ramp.join hn s A)))
  obtain ⟨B,hB,eB⟩ := test.separate hn (hs (site h).inside)
  have eq : B = (site h).labels H := by
    apply ZFSet.ext
    intro z
    rw [eB]
    constructor
    · rintro ⟨hz,s,_,A,_,e,eb⟩
      obtain ⟨p,rfl⟩ := ((site h).elements _).mp hz
      have es : s = p.s := real_inj (ZFSet.pair_inj.mp e).1
      have ea : A = p.A := real_inj (ZFSet.pair_inj.mp e).2
      rw [es,ea] at eb
      exact (site h).code_mem_labels ((mem_iff h hh p).mpr eb)
    · intro hz
      obtain ⟨⟨p,hp⟩,rfl⟩ := ZFSet.mem_range.mp hz
      exact ⟨(site h).point p,p.s,hs (Two.finite_real h p.fin),p.A,hs p.mem,rfl,
        path_bounds hh.1 hp⟩
  exact eq ▸ hB

end Mathias

namespace Collapse

variable {D : Set V} {K a b : V} {G : Set (P K)}

/-- The complement of a subcollection of rows, with both genericity
and equality of the two extensions. -/
theorem remaining_rows (h : TransitiveZF M) (hk : K ∈ M) (ha : a ∈ M)
    (hs : a ⊆ K) (hg : (site h hk).GroundGeneric G)
    (hn : TransitiveZF ((site h ha).ext (trace a G))) :
    ∃ d ∈ M, K = a ∪ d ∧ (∀ X ∈ a, X ∉ d) ∧
      ∃ hd : d ∈ (site h ha).ext (trace a G),
        (site hn hd).GroundGeneric (trace d G) ∧
        (site hn hd).ext (trace d G) = (site h hk).ext G := by
  obtain ⟨d,hd,eu,ed⟩ := complement h hk ha hs
  have hm := (site h ha).includes h (trace_generic h hk ha hs hg).1 hd
  exact ⟨d,hd,eu,ed,hm,tail_generic h hk ha hd eu ed hg hn hm,
    (tail_ext h hk ha hd eu ed hg hn hm).symm⟩

theorem interval_rows (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hg : (site h e.height).GroundGeneric G) (ha : a ∈ K) (hb : b ∈ K) (hab : a ⊆ b) :
    ∃ d : V, ∃ hd : d ∈ (site h (h.transitive e.height ha)).ext (trace a G),
      (site (stage_zf e h hg ha) hd).carrier ⊆ (site h (h.transitive e.height hb)).carrier ∧
      (site (stage_zf e h hg ha) hd).GroundGeneric (trace d (trace b G)) ∧
      (site (stage_zf e h hg ha) hd).ext (trace d (trace b G)) =
        (site h (h.transitive e.height hb)).ext (trace b G) := by
  have ma := h.transitive e.height ha
  have mb := h.transitive e.height hb
  have tg := trace_generic h e.height mb (e.ordinal.subset_of_mem hb) hg
  have er := remaining_rows h mb ma hab tg
  rw [trace_trace hab] at er
  obtain ⟨d,_,eu,_,hd,hg',ee⟩ := er (stage_zf e h hg ha)
  have ed : d ⊆ b := fun _ hz => eu.symm ▸ ZFSet.mem_union.mpr (Or.inr hz)
  refine ⟨d,hd,?_,hg',ee⟩
  intro z hz
  obtain ⟨p,rfl⟩ := ((site (stage_zf e h hg ha) hd).elements _).mp hz
  exact ((carrier h mb).choose_spec.2 _).mpr ⟨Condition.includeRows ed (decode d p),rfl⟩

end Collapse

end Idempotent_Ultrafilters.Universe
