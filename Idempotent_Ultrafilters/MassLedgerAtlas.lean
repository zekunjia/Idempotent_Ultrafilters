module

public import Idempotent_Ultrafilters.MassLedgerChart
public import Idempotent_Ultrafilters.MassLedgerRegistryEnumeration
public import Idempotent_Ultrafilters.MassAtlas
public import Idempotent_Ultrafilters.MassLedgerRegistryGraft

/-! # Realizing every internal event sequence by a single test -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

namespace Registry

variable {h₀ : TransitiveZF N} {hc₀ : InternalChoice N}
    {ν : ProbabilityMeasure (Signals N (carrier h₀))}

namespace Chart

variable (c : Chart h₀ hc₀ ν)

private theorem same {a b : V} (y : Signals N (carrier h₀))
    (co : ∀ t u : Member (carrier h₀), (indexing h₀).term t = (indexing h₀).term u →
      y (.inr (origin h₀,t)) = y (.inr (origin h₀,u)))
    (eq : (if e : a ∈ carrier h₀ then some ((indexing h₀).term ⟨_,e⟩) else none) =
      if e : b ∈ carrier h₀ then some ((indexing h₀).term ⟨_,e⟩) else none) :
    Syntax.lookup (origin h₀) y a = Syntax.lookup (origin h₀) y b := by
  unfold Syntax.lookup
  split <;> split
  · exact co _ _ (by simp_all)
  · simp_all
  · simp_all
  · rfl

theorem onto (hm : N.Countable) (f : ℕ → V) (mf : omegaGraph f ∈ N)
    (ev : ∀ i, c.model.stage.Event (f i)) :
    ∃ t : Member (carrier h₀), ∀ i, c.z.Meaning (c.row t.val i)
      {y | c.z.eval (f i) y = true} := by
  obtain ⟨u⟩ := nonempty h₀
  obtain ⟨Q,r,mr,_,_,eq⟩ := Realization.assemble (z := c.z) u mf
    (fun i => c.z.meaning (ev i)) (fun i => c.complete _ (ev i))
  obtain ⟨t,qt,ch⟩ := graft h₀ Q mr
  refine ⟨t,fun i => (c.row_meaning t i).congr ?_⟩
  filter_upwards [eq i,c.coherent_answers hm] with y he co
  have args : (indexing h₀).localSample (origin h₀) t (c.z.raw y) =
      (c.z.seed y,fun j => c.z.answers y (readAt r j)) :=
    Prod.ext (funext fun j => Syntax.shifted_origin h₀ _ _)
      (funext fun j => same (c.z.raw y) co (((indexing h₀).child t j).symm.trans (ch j)))
  change ((indexing h₀).circuit h₀).test (origin h₀) t i (c.z.raw y) = true ↔ _
  rw [(indexing h₀).evaluates,qt,args,Program.test,decide_eq_true_eq]
  exact he

noncomputable def atlas (hm : N.Countable) : c.model.stage.Atlas where
  labels := carrier h₀
  inside := mem h₀
  row := c.row
  yes := c.yes
  row_term := c.row_term
  yes_term ha := c.model.atom_term ((Term.param h₀.empty).pair ha h₀)
  event a ma := ⟨(c.answer_meaning ⟨a,ma⟩).event,fun i => (c.row_meaning ⟨a,ma⟩ i).event⟩
  complete f mf ev := by
    obtain ⟨t,w⟩ := c.onto hm f mf ev
    exact ⟨_,t.property,fun i =>
      ⟨(w i).refines (c.z.meaning (ev i)) (Eventually.of_forall fun _ => id),
        (c.z.meaning (ev i)).refines (w i) (Eventually.of_forall fun _ => id)⟩⟩

end Chart

end Registry

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
