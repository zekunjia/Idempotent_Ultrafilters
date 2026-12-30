module

public import Idempotent_Ultrafilters.MassSeedSample
public import Idempotent_Ultrafilters.MassFull
public import Idempotent_Ultrafilters.MassSeedInvariant
public import Idempotent_Ultrafilters.MassSeedReturn

/-! # Extending a prescribed table without changing any of its observations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {w z : V → ℝ}

set_option synthInstance.maxSize 512

/-- An arbitrary law, represented by its ground cylinder prices. The
auxiliary rows are sequences of clopen approximations. Readiness is
just the condition that these codes represent events in the completed
probability algebra. There is no saturation or coupling hypothesis. -/
structure PresentationLaw (N : Set V) where
  model : TransitiveZF N
  choice : InternalChoice N
  H : V
  mh : H ∈ N
  hered : ∀ t, t ∈ H ↔ HeredSmall N t
  B : V
  mb : B ∈ N
  sub : B ⊆ H
  w : V → ℝ
  charge : Charge N (world N H) w
  ready : ∀ t ∈ B, Ready N H B w t
  table : ProbabilityMeasure (Board N B)
  reads : Reads N H B w table

namespace PresentationLaw

variable (p : PresentationLaw N)

noncomputable def law := p.table.map (side (origin p.model))

def Stationary := ∀ a : Member (masks N), p.table.map (move p.model a) = p.table

def Recurrent (v : Mixed.Family) :=
  ∀ U ∈ v, ∀ F : Finset (Member (masks N) × Member p.B),
    ∀ᵐ b ∂p.table.toMeasure, {i ∈ U | ∀ q ∈ F, agrees q.2 i (side q.1 b)}.Infinite

theorem invariant (a : p.Stationary) : Invariant N p.H p.B p.w :=
  p.reads.invariant p.model p.mh p.sub a

theorem good (a : p.Stationary) (b : p.Recurrent v) : Good N p.H (family v) p.B p.w :=
  p.reads.good_of_recurrence p.model p.mh p.mb p.sub p.charge (p.invariant a) p.ready b

variable {M D₀ : Set V} {K : V} {G : Set (P K)}
  {e : InaccessibleCut M D₀ K} {h : TransitiveZF M}

theorem extend (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (m : Intermediate e h G N) (r : BranchReflection N v R) (mv : family v ∈ N)
    (free : Mixed.FreeOn (reals N) v) (good : Good N p.H (family v) p.B p.w) :
    ∃ d : System N ((site h e.height).ext G) v R, ∃ j : p.B ⊆ d.B,
      d.table.map (Restrict.boardMap j) = p.table := by
  have f : FreeBase (reals N) v :=
    ⟨free.subset,free.univ,free.empty,free.upward,free.inter,
      fun n => free.upward (Pure.tail p.model free n) (tail_mem_reals p.model n)
        (fun _ u => Nat.le_of_lt u)⟩
  obtain ⟨D,md,j,s,z,b,g,agree,all⟩ :=
    full_law_above p.model p.choice p.mh mv f p.mb p.sub p.charge good
  obtain ⟨ν,t⟩ := readings p.model (m.countable hm) p.mh md s b g
  refine ⟨⟨p.model,p.choice,p.H,p.mh,p.hered,D,md,s,z,b,g,all,ν,t,
    t.simultaneous e h hc hg r m (m.sub hg) free p.mh md s b g⟩,j,?_⟩
  exact Restrict.law j p.model p.mh p.mb p.sub good p.reads t agree

end PresentationLaw

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
