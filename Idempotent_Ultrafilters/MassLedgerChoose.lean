module

public import Idempotent_Ultrafilters.MassLedgerLanguage

/-! # Choosing countably many labelled programs by mutual refinement -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

namespace Realization

open Layout.Graft

variable {z : Realization d}

theorem select (u : Member d.B) {x : ℕ → V} (mx : omegaGraph x ∈ N) {A : ℕ → Set d.Sample}
    (m : ∀ i, z.Meaning (x i) (A i)) (a : ∀ i, z.Express (A i)) :
    ∃ (f : ℕ → Program N) (k : ℕ → ℕ) (b : ℕ → V),
      omegaGraph (fun i => (f i).raw) ∈ N ∧ MapCode N k ∧ omegaGraph b ∈ N ∧
        ∀ i, z.body (f i) (b i) (k i) =ᵐ[z.law.toMeasure] A i := by
  have h := d.model
  obtain ⟨T,mt,_,mem⟩ := Program.library h
  obtain ⟨P⟩ := Program.nonempty h
  let dec (p : V) := if e : p ∈ T then ((mem p).mp e).choose else P
  have eq (p : V) : (dec p).raw = if p ∈ T then p else P.raw := by
    unfold dec
    split
    · rename_i e
      exact ((mem p).mp e).choose_spec
    rfl
  have et {l} {p : Env l → V} (t : Term N p) : Term N fun v => (dec (p v)).raw := by
    simp only [eq]
    exact Model.if_mem t (Term.param mt) t (Term.param P.inside)
  let D (r : V) := d.output ∅ (leftPart (rightPart r))
    (Native.bank (dec (leftPart r)) h).raw (twice (num (rightPart (rightPart r))))
  have dt {l} {p : Env l → V} (t : Term N p) : Term N fun v => D (p v) :=
    d.output_term (Term.param h.empty) ((t.rightPart h).leftPart h)
      (Native.tests_term (p := fun v => dec (leftPart (p v))) h (et (t.leftPart h)))
      (twice_term h (((t.rightPart h).rightPart h).num h))
  let pred (i : ℕ) (r : V) := d.stage.site.refines (D r) (x i) ∧
    d.stage.site.refines (x i) (D r)
  have test : Definable N fun y : Env 2 => pred (num (y 0)) (y 1) := by
    have r := dt (Term.var N (1 : Fin 2))
    have t := Diagonal.term h mx ((first N 1).num h)
    exact (d.stage.site.test r t).and (d.stage.site.test t r)
  have ex (i) : ∃ r ∈ N, pred i r := by
    obtain ⟨Q,b,k,mb,g⟩ := a i
    have same : dec Q.raw = Q := Program.raw_inj
      ((eq _).trans (ite_eq_left ((mem _).mpr ⟨Q,rfl⟩)))
    refine ⟨_,ordered_mem h Q.inside (ordered_mem h mb (nat_mem_model h k)),?_⟩
    simp only [pred,D,leftPart_pair,rightPart_pair,num_nat,same]
    exact ⟨(below_iff h d.stage.alg d.charge g.event.2 (m i).event.2).mp
      (g.refines (m i) (Eventually.of_forall fun _ => id)),
      (below_iff h d.stage.alg d.charge (m i).event.2 g.event.2).mp
        ((m i).refines g (Eventually.of_forall fun _ => id))⟩
  obtain ⟨r,mr,q⟩ := choose_sequence h (d.choice.dependentChoice h) test ex
  let f (i) := dec (leftPart (r i))
  let k (i) := num (rightPart (rightPart (r i)))
  let b (i) := leftPart (rightPart (r i))
  have e := Diagonal.term h mr ((first N 0).num h)
  have mb : omegaGraph b ∈ N := omegaGraph_of_term h ((e.rightPart h).leftPart h)
  refine ⟨f,k,b,omegaGraph_of_term h (et (e.leftPart h)),
    omegaGraph_of_term h (((e.rightPart h).rightPart h).num h),mb,fun i => ?_⟩
  have w := z.body_meaning u (f i) (descend_pair h mb (pair_mem_omegaGraph.mpr
    (show b i = b i from rfl))).2 (k i)
  exact eventuallySubset_antisymm_iff.mpr ⟨w.below (m i)
    ((below_iff h d.stage.alg d.charge w.event.2 (m i).event.2).mpr (q i).1),
    (m i).below w ((below_iff h d.stage.alg d.charge (m i).event.2 w.event.2).mpr (q i).2)⟩

end Realization

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
