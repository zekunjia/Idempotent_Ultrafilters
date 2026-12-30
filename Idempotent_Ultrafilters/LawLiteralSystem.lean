module

public import Idempotent_Ultrafilters.LawLiteralRead
public import Idempotent_Ultrafilters.MassBoardRecurrence

/-! # One law for all ground layouts and all of their tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit Collapse RelativeL
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

namespace System

open Circuit.Position

variable {M D : Set V} {K : V} {G : Set (P K)}
  {e : InaccessibleCut M D K} {h : TransitiveZF M}

noncomputable def LiteralTerms (N : Set V) := range (Position.term (N := N))

theorem native_subset (N : Set V) : GroundTerms N ⊆ LiteralTerms N := by
  rintro _ ⟨p,j,hj,rfl⟩
  exact ⟨⟨p,j,hj,.native⟩,rfl⟩

theorem literal_listing (hm : M.Countable) (hc : InternalChoice M)
    (hl : build M ∅ = M) (hg : (site h e.height).GroundGeneric G)
    (m : Intermediate e h G N) (r : BranchReflection N v R)
    (free : Mixed.FreeOn (reals N) v)
    (d : System N ((site h e.height).ext G) v R) :
    let W := (site h e.height).ext G
    ∃ (a : Library N W) (C : Listing),
      let s := label d ∘ a.point m.zf
      let ν := d.law.map (sample numbers.toEmbedding s)
      Lists (a.point m.zf) C ∧ CodedTests W N C ∧ range C.term = LiteralTerms N ∧
      InternalTestLaw W N K R C ν ∧
      (∀ U ∈ v, ∀ F : Finset (Member (masks N) × ℕ),
        ∀ᵐ b ∂d.table.toMeasure, {k ∈ U | ∀ p ∈ F,
          C.tests p.2 (sample numbers.toEmbedding s (side p.1 b)) k =
            (sample numbers.toEmbedding s (side p.1 b)).2 p.2}.Infinite) ∧
      ∃ u ∈ reals W, ∃ f, MapCode W f ∧ ν.toMeasure (Sample.region u) = 1 ∧
        ∀ z ∈ Sample.region u, ∀ i k,
          C.tests i z k = Rel.Profile.Tag.reading f i z k := by
  intro W
  have hw := (site h e.height).generic_extension h hg
  obtain ⟨p,mp,onto⟩ := Program.enumerate e h hc hg m d.choice
  obtain ⟨a⟩ := library hw p mp onto
  obtain ⟨C,b,ix⟩ := Position.listing (a.next m.zf)
  have eq : range C.term = LiteralTerms N := by
    apply Subset.antisymm
    · rintro _ ⟨i,rfl⟩
      exact ⟨a.point m.zf i,(b.eq i).symm⟩
    rintro _ ⟨⟨P,k,op,s⟩,rfl⟩
    cases s with
    | native =>
      obtain ⟨j,t⟩ := a.onto ⟨P,P,P⟩
      have q : (a.row j).live k := by rw [t]; exact op
      refine ⟨Library.addr j 0 k,?_⟩
      rw [b.eq,a.term_at m.zf j 0 k q,t]
      rfl
    | literal L i x _ _ =>
      obtain ⟨j,t⟩ := a.onto L
      have q : (a.row j).live i := by rw [t]; exact x
      refine ⟨Library.addr j 1 i,?_⟩
      rw [b.eq,a.term_at m.zf j 1 i q,t]
      rfl
  have ms := a.labels_mem hw m.zf d (m.sub hg)
  have inside := (native_subset N).trans eq.ge
  have inter := b.interprets d
  have dir := b.direct d (m.countable hm)
  have full := d.complete_of_terms (m.countable hm) free.univ inter
    (fun P j o => inside ⟨P,j,o,rfl⟩) mp onto hw
  obtain ⟨u,mu,f,mf,big,ok⟩ := full_region hm hc hg m free d ms full dir
  have index := a.coded hw b ix
  exact ⟨a,C,b,index,eq,direct_law hm hc hl hg m r free d ms inter inside dir,
    fun _ hu F => d.recurrence_tests hu inter F,u,mu,f,mf,big,fun z hz => (ok z hz).2⟩

end System

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
