module

public import Idempotent_Ultrafilters.LawLiteralTree

/-! # Exact children and pointwise test substitution -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit Collapse RelativeL
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

namespace Circuit

structure Position (N : Set V) where
  program : Program N
  gate : ℕ
  query : 3 ≤ opcode program.raw gate
  slot : Slot program gate

namespace Position

variable (e : Position N)

noncomputable def term := e.slot.term

noncomputable def child : Position N → ℕ → Option (Position N)
  | ⟨p,k,_,.native⟩,n =>
    if h : p.below k n then some ⟨p,n,h.2,.native⟩ else none
  | ⟨p,_,_,.literal L i _ hc _⟩,n =>
    if h : L.live (L.target i n) then
      some ⟨p,_,hc.query _ h,.literal L _ h hc rfl⟩ else none

theorem child_term (n : ℕ) : e.term.child n = (e.child n).map term := by
  obtain ⟨p,k,op,a⟩ := e
  cases a with
  | native =>
    simp only [term,Slot.term,Program.tree_child,child]
    split <;> rfl
  | literal L i hi hc hk =>
    simp only [term,Slot.term,L.child hi,child]
    split <;> rfl

theorem child_program {n : ℕ} {b : Position N} (h : e.child n = some b) :
    b.program = e.program := by
  obtain ⟨p,k,op,a⟩ := e
  cases a <;> simp only [child] at h <;> split at h <;> cases h <;> rfl

noncomputable def args (β : ℕ → Bool) (n : ℕ) :=
  ((e.child n).map fun q => β q.gate).getD false

theorem substitute (z : Law.Sample) (m : ℕ) :
    ∃ β, (∀ j, e.program.below e.gate j → β j = z.2 j) ∧
      e.term.test ((z.1,e.args z.2),m) =
        (e.program.tree e.gate).test ((z.1,β),m) := by
  obtain ⟨p,k,op,a⟩ := e
  cases a with
  | native =>
    refine ⟨args ⟨p,k,op,.native⟩ z.2,fun j h => ?_,rfl⟩
    simp only [args,child,dite_eq_left h,Option.map_some,Option.getD_some]
  | literal L i hi hc hk =>
    subst k
    refine ⟨z.2,fun _ _ => rfl,?_⟩
    have eq : args ⟨p,_,op,.literal L i hi hc rfl⟩ z.2 = L.inputs i z.2 := by
      funext n
      simp only [args,child,Layout.inputs]
      split <;> rfl
    rw [eq]
    exact (congrArg (fun f => f ((z.1,L.inputs i z.2),m)) (L.root i)).trans
      (hc.exact_test i hi z m)

end Position

end Circuit

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
