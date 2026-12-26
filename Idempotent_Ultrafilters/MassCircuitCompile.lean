module

public import Idempotent_Ultrafilters.MassCircuitPaths
public import Idempotent_Ultrafilters.MassCircuitRoot

/-! # Compiling the labelled trees to well-founded internal programs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

open Words Law Law.Orbit

namespace Encoding

variable (E : Encoding) (c : Word ↪ ℕ) (t : Law.Term)

theorem founded : WellFounded (edge (E.raw c t)) := by
  refine Subrelation.wf ?_ (InvImage.wf (E.node t) (Tree.founded E))
  rintro _ i ⟨a,m,rfl⟩
  rw [op] at a
  exact ⟨a,m,by rw [E.branch c t a,node_extend]⟩

noncomputable def program (m : E.raw c t ∈ N) : Program N where
  matrix := E.matrix c t
  inside := m
  founded := E.founded c t
  root := by
    change 3 ≤ opcode (E.raw c t) 0
    simp [Tree.instruction]

theorem subtree {s : Law.Term} {a b} (e : E.node t a = E.node s b) :
    Matches (E.raw c t) (E.raw c s) a b := by
  refine ⟨fun i j => E.node t i = E.node s j,e,fun i j r => ?_⟩
  simp only [op]
  refine ⟨congrArg Tree.instruction r,?_,?_⟩
  · intro h
    cases u : E.node t i with
    | bit w => rw [E.atom c t u,E.atom c s (r.symm.trans u)]
    | _ => simp [u,Tree.instruction] at h
  · intro h m
    rw [E.branch c t h,E.branch c s (r ▸ h),node_extend,node_extend,r]

end Encoding

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit
