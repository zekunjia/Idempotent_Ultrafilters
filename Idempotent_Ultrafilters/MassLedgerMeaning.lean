module

public import Idempotent_Ultrafilters.MassLedgerEquation
public import Idempotent_Ultrafilters.MassLedgerSpaceRaw

/-! # Semantic correctness at every translated gate -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

namespace Realization

variable (z : Realization d) (q : Syntax N d.B)
  (g : Member (masks N)) (t : Member d.B)

theorem flip (i : ℕ) : z.Meaning (d.flip g.val i)
    {y | Syntax.shifted g (z.raw y) i = true} := by
  have a : z.Meaning (d.atom (nat i)) {y | z.raw y (.inl i) = true} :=
    z.meaning (d.bit_event (nat_coords N d.B i))
  by_cases e : nat i ∈ g.val
  · rw [Model.flip,ite_eq_left e]
    apply a.compl.congr
    exact Eventually.of_forall fun y => by simp [Syntax.shifted,e]
  · simpa [Model.flip,Syntax.shifted,e] using a

theorem answer (a : V) : z.Meaning (d.answer g.val a)
    {y | Syntax.lookup g (z.raw y) a = true} := by
  by_cases e : a ∈ d.B
  · simp only [Model.answer,Syntax.lookup,dite_eq_left e,ite_eq_left e]
    exact z.meaning (d.bit_event (pair_coords g.property e))
  · simpa [Model.answer,Syntax.lookup,e] using z.meaning_empty

def holds (i : ℕ) : Set d.Sample :=
  {y | (q.program t).reads (q.arguments g t (z.raw y)) i}

theorem at_gate {x : V} (mx : x ∈ N)
    (e : d.Solves g.val (q.input t.val) (q.program t).raw x) (i : ℕ) :
    z.Meaning (readAt x i) (z.holds q g t i) := by
  induction i using (q.program t).founded.induction with
  | h i ih =>
    rw [e i,Model.step]
    simp only [holds,Program.reads_eq (q.program t) _ i]
    split
    · simpa using z.meaning_empty
    split
    · simpa only [Syntax.arguments,Equiv.apply_symm_apply] using
        z.flip g (port (q.program t).raw i 0)
    split
    · rename_i a
      have u (j) : z.Meaning (readAt (inputs (q.program t).raw i x) j)
          (z.holds q g t (port (q.program t).raw i j)) := by
        rw [input_at]
        exact ih _ ⟨a.ge,j,rfl⟩
      apply (Meaning.merge (inputs_mem d.model (q.program t).inside mx i) u).compl.congr
      exact Eventually.of_forall fun y => by simp only [mem_compl_iff,mem_iUnion,
        holds,mem_ofPred_eq]
    · exact z.answer g _

theorem at_test (m : ℕ) : z.Meaning (d.test q (ZFSet.pair g.val t.val) m)
    {y | q.test g t m (z.raw y) = true} := by
  have mg := (mem_masks.mp g.property).1
  have mb := (q.input_term (Term.param (d.model.transitive d.mb t.property))).closed
    Fin.elim0 (fun i => Fin.elim0 i)
  let P := q.program t
  obtain ⟨x,mx,e⟩ := d.solution mg mb P.inside P.founded
  have w := z.at_gate q g t mx e (q.out t.val m)
  simp only [Model.test,leftPart_pair,rightPart_pair,← q.program_eq t,Syntax.test,decide_eq_true_eq]
  rw [d.output_eq mg mb P.inside P.founded mx e _ w.event]
  exact w

theorem agreement (m : ℕ) : z.Meaning (d.equation q (ZFSet.pair g.val t.val) m)
    {y | agrees t m (side g (q.board (z.raw y)))} := by
  have a : z.Meaning (d.atom (ZFSet.pair g.val t.val)) {y | z.raw y (.inr (g,t)) = true} :=
    z.meaning (d.bit_event (pair_coords g.property t.property))
  have b := z.at_test q g t m
  apply ((b.diff a).join (a.diff b)).compl.congr
  refine Eventually.of_forall fun y => ?_
  simp only [mem_compl_iff,mem_union,Set.mem_sdiff,mem_ofPred_eq,agrees,side,Syntax.board,
    Syntax.observe]
  cases q.test g t m (z.raw y) <;> cases z.raw y (.inr (g,t)) <;> decide

end Realization

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
