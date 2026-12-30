module

public import Idempotent_Ultrafilters.LawReindexPrograms

/-! # Enumerating all query instructions of a ground program library

A cover of pairs of numbers supplies program and instruction indices.
If the instruction is not a query, use the root of that same program.
Both resulting sequences belong to the model containing the library
enumeration; no additional choice principle there is required.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Program

open ForcingName

theorem enumerate_nodes {N W : Set V} (h : TransitiveZF W) (p : ℕ → Program N)
    (mp : omegaGraph (fun i => (p i).raw) ∈ W) (onto : Function.Surjective p) :
    ∃ (f : ℕ → Program N) (k : ℕ → ℕ),
      omegaGraph (fun i => (f i).raw) ∈ W ∧ MapCode W k ∧
      (∀ i, 3 ≤ opcode (f i).raw (k i)) ∧
      ∀ P : Program N, ∀ j, 3 ≤ opcode P.raw j → ∃ i, f i = P ∧ k i = j := by
  obtain ⟨A,ma,eq⟩ := cross_mem h h.infinity h.infinity
  obtain ⟨g,mg,fn,cov⟩ := (SmallSet.omega h).cross h (SmallSet.omega h) ma
    (fun z hz => (eq z).mp hz)
  let pairAt (i : ℕ) := applyGraph g (nat i)
  let f (i : ℕ) := p (num (leftPart (pairAt i)))
  let t (i : ℕ) := num (rightPart (pairAt i))
  let k (i : ℕ) := if 3 ≤ opcode (f i).raw (t i) then t i else 0
  have u := (Term.param mg).app ((first W 0).num h) h (fun _ _ => fn)
  have tf : Term W fun v : Env 1 => (f (num (v 0))).raw := by
    simpa only [readAt_graph] using (Term.param mp).readAt ((u.leftPart h).num h) h
  have tt : Number W fun v : Env 1 => t (num (v 0)) := (u.rightPart h).num h
  refine ⟨f,k,omegaGraph_of_term h tf,?_,?_,?_⟩
  · apply omegaGraph_of_term h
    apply Term.of_graph (fun _ _ => nat_mem_model h _)
    have good := Diagonal.le (a := fun _ => 3) (Term.param (nat_mem_model h 3))
      (opcode_term h tf.weaken tt.lift)
    have a := (first W 1).eq tt.weaken
    have b := (first W 1).eq (Term.param (nat_mem_model h 0))
    apply ((good.and a).or (good.neg.and b)).congr
    intro v _
    let i := num (drop v 0)
    change ((3 ≤ opcode (f i).raw (t i) ∧ v 0 = nat (t i)) ∨
      (¬ 3 ≤ opcode (f i).raw (t i)) ∧ v 0 = nat 0) ↔ v 0 = nat (k i)
    by_cases e : 3 ≤ opcode (f i).raw (t i) <;> simp [k,e]
  · intro i
    unfold k
    split
    · assumption
    · exact (f i).root
  · intro P j hj
    obtain ⟨m,rfl⟩ := onto P
    obtain ⟨i,hi⟩ := cov _ ((eq _).mpr ⟨_,nat_mem_omega m,_,nat_mem_omega j,rfl⟩)
    have e := fn.apply_eq hi
    exact ⟨i,by simp [f,k,t,pairAt,e,hj]⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Program
