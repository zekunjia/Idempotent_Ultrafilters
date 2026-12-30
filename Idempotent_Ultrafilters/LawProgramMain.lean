module

public import Idempotent_Ultrafilters.LawProgramWitness

/-! # Realizers for the full language of ground tests

The law on a list of all query terms needs no additional coordinates
for the auxiliary rows used to build it. The same holds on any larger
interpreted list. All conclusions use one fixed marginal.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit Collapse RelativeL
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} (d : System N W v R)

set_option synthInstance.maxSize 512

variable {M D : Set V} {K : V} {G : Set (P K)}
  {e : InaccessibleCut M D K} {h : TransitiveZF M}
  (hm : M.Countable) (hc : InternalChoice M) (hl : build M ∅ = M)
  (hg : (site h e.height).GroundGeneric G)
  (m : Intermediate e h G N) (r : BranchReflection N v R)
  (free : Mixed.FreeOn (reals N) v)

def GroundTerms (N : Set V) : Set Law.Term :=
  {t | ∃ P : Program N, ∃ j, 3 ≤ opcode P.raw j ∧ P.tree j = t}

structure TestLaw (W N : Set V) (K : V) (R : Set ℕ) (C : Listing)
    (ν : ProbabilityMeasure Law.Sample) : Prop where
  fair : ν.map Prod.fst = Law.fair
  coded : Dyadic.code (ν.map (Dyadic.sampleDigits (Dyadic.weave numbers))) ∈ reals W
  paired : ∀ A ∈ reals W, ∀ X ∈ reals W, X ⊆ R → X.Infinite →
    ∃ π : ProbabilityMeasure Triple, Coupling C ν.toMeasure (numbers ⁻¹' A) π ∧
      Meets C (numbers ⁻¹' A) π X ∧ Dyadic.code (π.map (tripleDigits numbers)) ∈ reals W
  bounded : ∃ U : Set Law.Sample, MeasurableSet U ∧ ν.toMeasure U = 1 ∧
    ∀ z ∈ U, (∃ Y, Law.Realizes C.tests z Y) ∧
      (Dyadic.sampleCode (Dyadic.weave numbers) z ∈ reals W → BoundedSample W N K C.tests z)

include hm hc hl hg m r free in
theorem test_law (d : System N ((site h e.height).ext G) v R)
    {C : Listing} {s : ℕ → Member d.B}
    (ms : omegaGraph (fun i => (s i).val) ∈ (site h e.height).ext G)
    (a : Interprets d.law numbers.toEmbedding s C.tests)
    (cover : GroundTerms N ⊆ range C.term) :
    TestLaw ((site h e.height).ext G) N K R C (d.law.map (sample numbers.toEmbedding s)) := by
  have hw := (site h e.height).generic_extension h hg
  have sub := m.sub hg
  have small := m.countable hm
  obtain ⟨p,mp,onto⟩ := Program.enumerate e h hc hg m d.choice
  have full := d.complete_of_terms small free.univ a
    (fun P j op => cover ⟨P,j,op,rfl⟩) mp onto hw
  refine ⟨?_,d.marginal_code numbers s hw sub ms,?_,?_⟩
  · rw [Law.Cube.map_map _ measurable_fst (sample_measurable _ _)]
    exact d.fair _
  · intro A ma X mx sx xi
    exact coded_of_consistent numbers hc hg m r free d s ms
      (d.coherent_answers small free.univ a) a ma mx sx xi
  · obtain ⟨U,mu,b,q⟩ := full.borel small free.univ a
    refine ⟨U,mu,b,fun z hz => ?_⟩
    have x := q z hz
    obtain ⟨Y,_,hy⟩ := x.1
    exact ⟨⟨Y,hy⟩,fun mz => x.bounded hc hl hg m full ms (full.column hw sub ms x mz 0)⟩

structure InternalTestLaw (W N : Set V) (K : V) (R : Set ℕ) (C : Listing)
    (ν : ProbabilityMeasure Law.Sample) : Prop extends TestLaw W N K R C ν where
  localPairs : LocalPairs W R C.tests ν
  region : ∃ u ∈ reals W, IsGδ (Sample.region u) ∧ ν.toMeasure (Sample.region u) = 1 ∧
    ∀ z ∈ Sample.region u, (∃ Y, Law.Realizes C.tests z Y) ∧
      (Rel.Profile.Tag.raw z ∈ reals W → BoundedSample W N K C.tests z)

theorem TestLaw.coupled {K : V} {C : Listing} {ν : ProbabilityMeasure Law.Sample}
    (law : TestLaw W N K R C ν) (hw : TransitiveZF W) :
    ∀ A ∈ reals W, ∀ X ∈ reals W, X ⊆ R → X.Infinite →
      Law.Coupled ν.toMeasure (Law.Paired C.tests (Arrays.mask A) X) := by
  intro A ma X mx sx xi
  obtain ⟨π,cp,meet,_⟩ := law.paired _ (shift_mem hw ma 1) X mx sx xi
  have eq : Arrays.mask A = numbers ⁻¹' Universe.shift A 1 := by
    ext w
    change encode w ∈ A ↔ encode w - 1 + 1 ∈ A
    have pos := lo_lt_encode w
    rw [show encode w - 1 + 1 = encode w by omega]
  rw [eq]
  exact cp.coupled meet

include hm hc hl hg m r free in
theorem direct_law (d : System N ((site h e.height).ext G) v R)
    {C : Listing} {s : ℕ → Member d.B}
    (ms : omegaGraph (fun i => (s i).val) ∈ (site h e.height).ext G)
    (a : Interprets d.law numbers.toEmbedding s C.tests)
    (cover : GroundTerms N ⊆ range C.term) (b : d.Direct s C.tests) :
    InternalTestLaw ((site h e.height).ext G) N K R C
      (d.law.map (sample numbers.toEmbedding s)) := by
  have hw := (site h e.height).generic_extension h hg
  have dc := ((site h e.height).full_choice h hg.1 hw hc).dependentChoice hw
  have inc := m.sub hg
  have law := test_law hm hc hl hg m r free d ms a cover
  obtain ⟨p,mp,onto⟩ := Program.enumerate e h hc hg m d.choice
  have q := d.complete_of_terms (m.countable hm) free.univ a
    (fun P j op => cover ⟨P,j,op,rfl⟩) mp onto hw
  obtain ⟨u,mu,f,mf,big,ok⟩ := full_region hm hc hg m free d ms q b
  refine ⟨law,reflect_pairs hw dc mu mf big (fun z hz => (ok z hz).2) ?_,
    u,mu,Sample.region_gdelta _,big,?_⟩
  · exact law.coupled hw
  intro z hz
  have x := (ok z hz).1
  obtain ⟨Y,_,hy⟩ := x.1
  exact ⟨⟨Y,hy⟩,fun mz => x.bounded hc hl hg m q ms (q.column hw inc ms x mz 0)⟩

include hm hc hl hg m r free in
theorem all_queries (d : System N ((site h e.height).ext G) v R) :
    let W := (site h e.height).ext G
    ∃ (C : Listing) (s : ℕ → Member d.B), range C.term = GroundTerms N ∧
      omegaGraph (fun i => (s i).val) ∈ W ∧ Interprets d.law numbers.toEmbedding s C.tests ∧
      InternalTestLaw W N K R C (d.law.map (sample numbers.toEmbedding s)) := by
  intro W
  have hw := (site h e.height).generic_extension h hg
  obtain ⟨p,mp,onto⟩ := Program.enumerate e h hc hg m d.choice
  obtain ⟨f,k,mf,mk,op,all⟩ := Program.enumerate_nodes hw p mp onto
  obtain ⟨C,eq,ix,a⟩ := Program.indexed_law d f k op all
  have ms := Program.gateLabels_mem d hw (m.sub hg) f k mf mk op
  have cover : range C.term = GroundTerms N := by
    ext t
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨f i,k i,op i,(eq i).symm⟩
    · rintro ⟨P,j,oj,rfl⟩
      obtain ⟨i,b,c⟩ := all P j oj
      exact ⟨i,by rw [eq,b,c]⟩
  exact ⟨C,_,cover,ms,a,direct_law hm hc hl hg m r free d ms a cover.ge
    (d.direct_queries (m.countable hm) f k op eq ix)⟩

/-- The initial real and reservoir are arbitrary. In particular this
construction does not assume a coherent total array exists. -/
theorem ground_test_law (e : InaccessibleCut M D K) (h : TransitiveZF M) (hm : M.Countable)
    (hc : InternalChoice M) (hl : build M ∅ = M) (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    ∀ z ∈ reals W, ∀ X ∈ reals W, X.Infinite →
    ∃ N : Set V, ∃ v : Mixed.Family, ∃ R ∈ reals W,
      Intermediate e h G N ∧ z ∈ reals N ∧ family v ∈ N ∧ SelectiveOn N v ∧
      X ∈ v ∧ R ⊆ X ∧ Pseudo v R ∧ BranchReflection N v R ∧
      ∃ (C : Listing) (ν : ProbabilityMeasure Law.Sample),
        range C.term = GroundTerms N ∧ InternalTestLaw W N K R C ν := by
  intro W z mz X mx xi
  obtain ⟨N,v,R,mr,m,_,zn,mv,sel,xv,sx,ps,r,⟨d⟩⟩ := supply e h hm hc hg z mz X mx xi
  obtain ⟨C,s,eq,_,_,law⟩ := all_queries hm hc hl hg m r sel.1 d
  exact ⟨N,v,R,mr,m,zn,mv,sel,xv,sx,ps,r,C,_,eq,law⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
