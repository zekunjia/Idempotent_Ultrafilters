module

public import Idempotent_Ultrafilters.LawLiteralExample
public import Idempotent_Ultrafilters.LawLiteralHalf
public import Idempotent_Ultrafilters.IdealExtraObstruction

/-! # A single law for every ground tree, including all its literal subtrees -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit Collapse RelativeL
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

namespace System

open Rel.Profile.Tag

/-- No compilation certificate is required of the input data. -/
theorem layout_mem (h : TransitiveZF N) (L : Layout N) {i : ℕ} (hi : L.live i) :
    L.tree i ∈ LiteralTerms N :=
  ⟨⟨L.program h,_,(L.compiles h).query i hi,.literal L i hi (L.compiles h) rfl⟩,rfl⟩

theorem literal_terms_iff (h : TransitiveZF N) (t : Law.Term) :
    t ∈ LiteralTerms N ↔ t ∈ GroundTerms N ∨ ∃ (L : Layout N) (i : ℕ), L.live i ∧ L.tree i = t := by
  constructor
  · rintro ⟨⟨p,k,q,s⟩,rfl⟩
    cases s with
    | native => exact .inl ⟨p,k,q,rfl⟩
    | literal L i a _ _ => exact .inr ⟨L,i,a,rfl⟩
  · rintro (b|⟨L,i,a,rfl⟩)
    · exact native_subset N b
    · exact layout_mem h L a

theorem native_strict (h : TransitiveZF N) : GroundTerms N ⊂ LiteralTerms N := by
  obtain ⟨L,x,missing⟩ := Layout.exists_non_native h
  exact ⟨native_subset N,fun inc => missing (inc (layout_mem h L x))⟩

/-- The same law works for every choice of rule and signed compact classes. -/
theorem literal_law {M D : Set V} {K : V} {G : Set (P K)}
    (e : InaccessibleCut M D K) (h : TransitiveZF M) (hm : M.Countable)
    (hc : InternalChoice M) (hl : build M ∅ = M) (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    ∀ z ∈ reals W, ∀ X ∈ reals W, X.Infinite →
    ∃ N : Set V, ∃ v : Mixed.Family, ∃ R ∈ reals W,
      Intermediate e h G N ∧ z ∈ reals N ∧ family v ∈ N ∧ SelectiveOn N v ∧
      X ∈ v ∧ R ⊆ X ∧ Pseudo v R ∧ BranchReflection N v R ∧
      ∃ (C : Listing) (ν : ProbabilityMeasure Law.Sample),
        range C.term = LiteralTerms N ∧
        (∀ (L : Layout N) i, L.live i → ∃ j, C.term j = L.tree i) ∧
        Position.CodedTests W N C ∧ InternalTestLaw W N K R C ν ∧
        ∀ F : Words.Family, Arrays.Internal (overReals W) F → Arrays.Total (overReals W) F →
        Coherent F → ∀ J : Bool → Mixed.Family, (∀ b, Dyadic.Closed W (J b)) →
        Signs W C.tests J F → ν.toMeasure.real (combined J) ≤ 1 / 2 := by
  intro W z mz X mx xi
  obtain ⟨N,v,R,mr,m,_,zn,mv,sel,xv,sx,ps,r,⟨d⟩⟩ := supply e h hm hc hg z mz X mx xi
  obtain ⟨a,C,_,idx,eq,t,_,u,mu,f,mf,big,ok⟩ := literal_listing hm hc hl hg m r sel.1 d
  refine ⟨N,v,R,mr,m,zn,mv,sel,xv,sx,ps,r,C,_,eq,fun L _ b =>
    eq.ge (layout_mem m.zf L b),idx,t,?_⟩
  intro F int tot co J cl sound
  have hw : TransitiveZF W := (site h e.height).generic_extension h hg
  have n := least_reals hw
  obtain ⟨x,mx,ex⟩ := int
  exact original_half e h hm hc hg mr ps.1 t.toTestLaw mu mf big ok ⟨x,n.sub mx,ex⟩
    ((Arrays.total_absolute n.zf hw n.same).mp tot) co cl sound rfl

end System

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
