module

public import Idempotent_Ultrafilters.OrdinalRealNames
public import Idempotent_Ultrafilters.SequenceSeparation
public import Idempotent_Ultrafilters.CollapseModels

/-! # Replacing the real coordinate by the first uncountable ordinal -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.SequenceSite

open ForcingName

variable {M S : Set V} {A K : V} {G : Set (P M A)} {k : ℕ}

/-- Read the graph union using only the set of enabled condition codes. -/
theorem entry_named (h : TransitiveZF M) (ma : A ∈ M)
    (hg : (site h ma).GroundGeneric G) (mg : (site h ma).labels G ∈ S)
    {i t : Env k → V} (hi : Expr ((site h ma).ext G) S i) (ht : Expr ((site h ma).ext G) S t) :
    Named ((site h ma).ext G) S fun v => ZFSet.pair (i v) (t v) ∈ graph G := by
  let Z := site h ma
  let N := Z.ext G
  have hn := Z.generic_extension h hg
  have mm : Z.labels G ∈ N ∩ S := ⟨Z.generic_mem h hg.1,mg⟩
  have test : Named N S fun v => ∃ a ∈ N, ∃ g ∈ N,
      ZFSet.pair a g ∈ Z.labels G ∧ ZFSet.pair (i v) (t v) ∈ g := by
    apply Named.someValue
    apply Named.someValue
    have y := top N S (k+1)
    exact ((Expr.param mm).relation (top N S k).weaken y hn).and
      (y.relation hi.weaken.weaken ht.weaken.weaken hn)
  apply test.congr
  intro v _
  rw [graph,mem_graph]
  constructor
  · rintro ⟨a,_,g,_,e,d⟩
    obtain ⟨p,eq⟩ := ZFSet.mem_range.mp e
    change p.val.code = ZFSet.pair a g at eq
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp (((p.val.spec h ma).2.2.2).trans eq)
    exact ⟨p,d⟩
  · rintro ⟨p,d⟩
    obtain ⟨md,mf,_,eq⟩ := p.val.spec h ma
    exact ⟨_,Z.includes h hg.1 md,_,Z.includes h hg.1 mf,ZFSet.mem_range.mpr ⟨p,eq.symm⟩,d⟩

variable {H : Set (P M (family (reals M)))}

/-- The domain is exactly the first uncountable ordinal: the union
covers all reals and every proper initial segment is countable. -/
theorem indices_eq (h : TransitiveZF M) (hg : (realSite h).GroundGeneric H)
    (eq : reals M = reals ((realSite h).ext H))
    (first : FirstUncountable ((realSite h).ext H) K) : indices H = K := by
  let Z := realSite h
  have hn := Z.generic_extension h hg
  have o : (indices H).IsOrdinal := length_ordinal h (reals_mem h) (Subtype.val : H → _)
  rcases o.mem_trichotomous first.2.1 with lt|e|gt
  · exfalso
    apply uncountable_reals hn
    rw [← eq]
    exact (first.2.2.2 _ lt).of_cover hn (graph_mem h (reals_mem h) hg)
      (functional h (reals_mem h) hg) (onto h (reals_mem h) hg)
  · exact e
  · obtain ⟨p,ep⟩ := mem_length.mp gt
    have v := p.val.valid h (reals_mem h)
    obtain ⟨f,mf,fn,ef⟩ := v.small.subset (v.ord.subset_of_mem ep)
    exact (first.2.2.1 ⟨f,Z.includes h hg.1 mf,fn,ef⟩).elim

theorem ordinal_argument (h : TransitiveZF M) (hg : (realSite h).GroundGeneric H)
    (eq : reals M = reals ((realSite h).ext H))
    (first : FirstUncountable ((realSite h).ext H) K)
    (mg : (realSite h).labels H ∈ S)
    {f : ClassMap ((realSite h).ext H) S}
    (surj : f.Onto (family (reals ((realSite h).ext H)))) :
    ∃ r : ClassMap ((realSite h).ext H) S, r.Onto K := by
  let Z := realSite h
  let N := Z.ext H
  have hn := Z.generic_extension h hg
  have code : Z.labels H ∈ hullOf N S := hull_intro ⟨Z.generic_mem h hg.1,mg⟩
  obtain ⟨d,ok⟩ := ClassMap.totalize (S := S) hn
    (fun _ i x => ZFSet.pair i x ∈ graph H)
    (fun _ i x => entry_named h (reals_mem h) hg code i x)
    (fun _ _ _ _ p q => functional h (reals_mem h) hg p q)
  let r : ClassMap N S :=
    ⟨fun a i => f.act a (d.act a i),
      fun a ma i mi => f.mem a ma _ (d.mem a ma i mi),
      fun ha hi hx => f.graph ha (d.expr ha hi) hx⟩
  refine ⟨r,fun x mx => ?_⟩
  obtain ⟨a,ma,oa,t,mt,u⟩ := surj x mx
  have m := hn.transitive (reals_mem hn) mt
  rw [← eq] at mt
  obtain ⟨i,mi,hit⟩ := onto h (reals_mem h) hg t mt
  exact ⟨a,ma,oa,i,(indices_eq h hg eq first) ▸ mi,(congrArg (f.act a) (ok a i t m hit)).trans u⟩

end Idempotent_Ultrafilters.Universe.SequenceSite
