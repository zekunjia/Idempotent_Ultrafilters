module

public import Idempotent_Ultrafilters.MassLedgerChart
public import Idempotent_Ultrafilters.LawGroundApprox

/-! # One local sequence for the seed, root, and immediate children -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

namespace Local

open System.GroundMass Indexing
open scoped symmDiff

variable (d) (q : Syntax N d.B)

noncomputable def slot (a : V) (j : ℕ) :=
  if j = 0 then a else readAt (q.input a) (j-1)

noncomputable def inputs (a : V) := omegaGraph fun i =>
  if i = i/2+i/2 then bit N (coords N d.B) (nat (i/2))
  else readAt (d.answer ∅ (slot d q a (i/2))) 0

theorem inputs_term {k} {param : Env k → V} (ha : Term N param) :
    Term N fun u => inputs d q (param u) := by
  have h := d.model
  apply Term.graph_by h
  have i := (first N k).num h
  have a := Layout.half_term h i
  have e := (i.eq (plus h a a)).congr fun _ _ => nat_inj.eq_iff
  have x := bit_term h (Term.param (coords_mem h d.mb)) a
  have y : Term N fun u : Env (k+1) => readAt (d.answer ∅ (slot d q (param (drop u)) (num (u 0)/2))) 0 :=
    (d.answer_term (Term.param h.empty) (switch_term h a 0 ha.weaken
      ((q.input_term ha.weaken).readAt (Layout.back_term h a) h))).readAt (Layout.constant h 0) h
  apply Term.of_graph
  · intro u hu
    split
    · exact x.closed u hu
    · exact y.closed u hu
  have z := first N (k+1)
  have w := e.reindex (Fin.succ : Fin (k+1) → Fin (k+2))
  apply ((w.and (z.eq x.weaken)).or (w.neg.and (z.eq y.weaken))).congr
  intro u _
  simp only [drop,Function.comp_apply]
  split <;> tauto

noncomputable def wires (t : Member d.B) (x : Signals N d.B) : Listing.Wire → Bool :=
  Sum.elim (fun w => x (.inl (numbers w))) fun i =>
    Syntax.lookup (origin d.model) x (slot d q t.val i)

noncomputable def digits (t : Member d.B) (x : Signals N d.B) := wires d q t x ∘ Dyadic.weave numbers

theorem continuous (t : Member d.B) : Continuous (digits d q t) := by
  have c : Continuous (wires d q t) := by
    apply continuous_pi
    rintro (i|j)
    · exact continuous_apply _
    simp only [wires,Sum.elim_inr,Syntax.lookup]
    split
    · exact continuous_apply _
    · exact continuous_const
  exact continuous_pi fun _ => (continuous_apply _).comp c

theorem read (t : Member d.B) {x : V} (hx : x ∈ d.stage.X) (i : ℕ) :
    digits d q t (d.raw x) i = true ↔ x ∈ readAt (inputs d q t.val) i := by
  change x ∈ internalPower N (coords N d.B) at hx
  have cases : (∃ n, i = n+n) ∨ ∃ n, i = n+n+1 := by
    by_cases e : i % 2 = 0
    · exact Or.inl ⟨i/2,by omega⟩
    · exact Or.inr ⟨i/2,by omega⟩
  rcases cases with ⟨n,rfl⟩|⟨n,rfl⟩
  · simp only [inputs,readAt_graph,show (n+n)/2 = n by omega,ite_true,digits,
      Function.comp_apply,Dyadic.weave_even,wires,Sum.elim_inl,Equiv.apply_symm_apply,
      Model.raw,decide_eq_true_eq,mem_bit,and_iff_right hx]
  rw [inputs,readAt_graph,show (n+n+1)/2 = n by omega,ite_eq_right (by omega)]
  simp only [digits,Function.comp_apply,Dyadic.weave_odd,wires,Sum.elim_inr,
    Model.answer,Syntax.lookup]
  split
  · simp only [Model.raw,origin,Model.atom,readAt_constant,mem_bit,
      and_iff_right hx]
    exact decide_eq_true_eq.to_iff
  · simp only [readAt_constant,ZFSet.notMem_empty,Bool.false_eq_true]

end Local

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
