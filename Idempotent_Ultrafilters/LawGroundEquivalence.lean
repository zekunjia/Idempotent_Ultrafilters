module

public import Idempotent_Ultrafilters.LawGroundExpand
public import Idempotent_Ultrafilters.LawGroundDomain
public import Idempotent_Ultrafilters.LawGraftNative

/-! # Equivalence between literal terms and ground-coded well-founded trees -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Ground

open ForcingName Set Words External
open scoped Classical

variable {N : Set V} {k : ℕ} {i j : Env k → ℕ} {F : External.Family}

set_option synthInstance.maxSize 512

theorem gate_symbol (h : TransitiveZF N) (P : Program N) (a : Number N i) :
    Number N fun u => symbol (gateTree P (i u)) := by
  have e (x : ℕ) : symbol (gateTree P x) =
      let y := x-1
      let v := opcode P.raw y
      if x = 0 then Nat.pair 0 0 else if v = 0 then Nat.pair 0 0
      else if v = 1 then Nat.pair 1 (port P.raw y 0)
      else if v = 2 then Nat.pair 2 0 else Nat.pair 3 (y/2) := by
    unfold gateTree
    split
    · simp_all [symbol]
    · rw [expand_eq]
      simp only
      split_ifs <;> simp_all [symbol]
      exact numbers.apply_symm_apply _
  have y := back_term h a
  have g := Term.param (n := k) P.inside
  have v := opcode_term h g y
  have z := constant (k := k) h (Nat.pair 0 0)
  simp only [e]
  exact branch (eq_term h a 0) z (branch (eq_term h v 0) z
    (branch (eq_term h v 1) (pair_term h (constant h 1) (port_term h g y (constant h 0)))
      (branch (eq_term h v 2) (constant h (Nat.pair 2 0))
        (pair_term h (constant h 3) (half_term h y)))))

variable (L : Layout N) (r : ℕ)

noncomputable def firstGate (x n : ℕ) :=
  port L.tests.raw (port L.directory.raw (visit L r x - 1 + 1) 1) n + 1

noncomputable def unfoldTests : External.Family :=
  fun x n => gateTree L.tests (firstGate L r x n)

theorem gate_binary (h : TransitiveZF N) : Binary N (firstGate L r) := by
  intro k u v a b
  have s := run_internal h (move_binary L h) (constant h (r+1)) a
  have d := port_term h (Term.param L.directory.inside) ((back_term h s).succ h) (constant h 1)
  exact (port_term h (Term.param L.tests.inside) d b).succ h

theorem internal_labels (h : TransitiveZF N) : labels (unfoldTests L r) ∈ N := by
  apply omegaGraph_of_term h
  obtain ⟨x,y⟩ := split_term h ((first N 0).num h)
  obtain ⟨a,b⟩ := split_term h x
  simp only [nodeAt,unfoldTests,walk_eq]
  exact gate_symbol h L.tests (run_internal h (down_binary L.tests h)
    (gate_binary L r h a b) y)

theorem coded_tree (h : TransitiveZF N) (p : L.live r) :
    Coded N (L.tree r) (unfoldTests L r) := by
  refine ⟨domain_mem L h p,internal_labels L r h,?_⟩
  intro i s a m z
  rcases visit_iff L p i with ⟨_,e⟩|⟨j,v,_,e⟩
  · simp [a] at e
  obtain rfl := Option.some.inj (a.symm.trans e)
  simp only [unfoldTests,firstGate,gateTree,Nat.succ_ne_zero,ite_false,
    v,Nat.add_sub_cancel,root,test,Program.test,decide_eq_true_eq]
  exact expand_correct _ z _

theorem literal_iff_coded (h : TransitiveZF N) (t : Law.Term) :
    t ∈ System.LiteralTerms N ↔ ∃ f, Coded N t f := by
  refine ⟨fun b => ?_,fun ⟨_,c⟩ => covered h c⟩
  obtain ⟨L,x,p,rfl⟩ := (Graft.Native.literal_iff h t).mp b
  exact ⟨_,coded_tree L x h p⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Ground
