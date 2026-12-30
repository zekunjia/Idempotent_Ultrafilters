module

public import Idempotent_Ultrafilters.MassSeedExtension

/-! # Reading a prescribed law on literal terms, without a choice of enumeration -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {w z : V → ℝ}

set_option synthInstance.maxSize 512

namespace PresentationLaw

variable (p : PresentationLaw N) (f : Law.Term → Member p.B)

/-- The columns marked by a numerical argument are the actual Borel
tests. Absent children read false. This is a specification of which
random variables the ground event codes denote, not a return condition. -/
def Names : Prop :=
  ∀ t ∈ System.LiteralTerms N, ∀ᵐ y ∂p.law.toMeasure, ∀ x : ℕ,
    t.test (((fun i => y (.inl (numbers i))),
      fun k => ((t.child k).map (fun u => y (.inr (f u,none)))).getD false),x) =
      y (.inr (f t,some x))

noncomputable def marginal (t : ℕ → Law.Term) :=
  p.law.map (sample numbers.toEmbedding (f ∘ t))

theorem interprets (a : p.Names f) {L : Listing} (sub : range L.term ⊆ System.LiteralTerms N) :
    Interprets p.law numbers.toEmbedding (f ∘ L.term) L.tests := by
  filter_upwards [ae_all_iff.mpr (fun i => a (L.term i) (sub (mem_range_self i)))] with y hy
  intro i x
  have u := hy i x
  simp only [Circuit.child,Option.map_map] at u
  exact u

theorem pull (t : ℕ → Law.Term) (u : ℕ → ℕ) :
    p.marginal f (t ∘ u) = (p.marginal f t).map (Reindex.pull u) := by
  rw [marginal,marginal,Law.Cube.map_map _ (Reindex.continuous u).measurable (sample_measurable _ _)]
  rfl

variable {M D₀ : Set V} {K : V} {G : Set (P K)}
  {e : InaccessibleCut M D₀ K} {h : TransitiveZF M}

theorem transfer (hm : M.Countable) (hc : InternalChoice M) (hl : build M ∅ = M)
    (hg : (site h e.height).GroundGeneric G) (m : Intermediate e h G N)
    (r : BranchReflection N v R) (mv : family v ∈ N) (free : Mixed.FreeOn (reals N) v)
    (stat : p.Stationary) (ret : p.Recurrent v) (names : p.Names f) :
    let W := (site h e.height).ext G
    ∃ L : Listing, range L.term = System.LiteralTerms N ∧ Position.CodedTests W N L ∧
      System.InternalTestLaw W N K R L (p.marginal f L.term) ∧
      System.Projected W N R L (p.marginal f L.term) := by
  intro W
  obtain ⟨d,j,u⟩ := p.extend hm hc hg m r mv free (p.good stat ret)
  obtain ⟨a,L,l,t,q,b,_⟩ := System.literal_listing hm hc hl hg m r free d
  have w := (site h e.height).generic_extension h hg
  have wc := (site h e.height).full_choice h hg.1 w hc
  have v₀ : d.law.map (Restrict.sheet j) = p.law := Restrict.side_law j (origin p.model) u
  have i := Restrict.interpreted j v₀ (p.interprets f names q.le)
  have y := Restrict.same d (m.countable hm) free.univ i (l.interprets d)
  refine ⟨L,q,t,?_⟩
  rw [marginal,← Restrict.sample_law j v₀,y]
  exact ⟨b,b.toTestLaw.projected m.zf w wc l⟩

end PresentationLaw

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
