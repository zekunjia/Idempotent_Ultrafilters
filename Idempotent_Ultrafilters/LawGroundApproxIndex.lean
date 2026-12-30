module

public import Idempotent_Ultrafilters.LawGroundApproxRead

/-! # Ground addresses of an answer and its immediate children -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.GroundMass

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512


variable (q : Position N)

/-- Position zero denotes the root. Positive positions denote the
corresponding child slot; a zero entry means absent. -/
noncomputable def slots : ℕ → ℕ
  | 0 => q.gate+1
  | n+1 => Position.mark ((q.child n).map Position.gate)

noncomputable def address := ZFSet.pair q.program.raw (omegaGraph fun j => nat (slots q j))

noncomputable def addresses (N : Set V) :=
  ZFSet.prod (pool N) (internalPower N (ZFSet.prod ZFSet.omega ZFSet.omega))

theorem addresses_mem (h : TransitiveZF N) : addresses N ∈ N :=
  ((Term.param (pool_mem h)).product
    (((Term.param h.infinity).product (Term.param h.infinity) h).internalPower h)
    h).closed Fin.elim0 (fun i => Fin.elim0 i)

open Layout in
theorem child_term (h : TransitiveZF N) {k} {i : Env k → ℕ} (a : Number N i) :
    Number N fun u => slots q (i u+1) := by
  obtain ⟨P,j,hj,s⟩ := q
  cases s with
  | native =>
    have m := branch (Program.below_def (P := fun _ => P) h (Term.param P.inside)
      (Layout.constant h j) a) (a.succ h) (Layout.constant h 0)
    convert m using 1
    funext u
    by_cases b : P.below j (i u) <;> simp [slots,Position.child,b,Position.mark]
  | literal L r _ _ _ =>
    have t := port_term h (Term.param L.shape.inside) (Layout.constant h r) a
    have m := branch (Diagonal.le (Layout.constant h 3)
      (opcode_term h (Term.param L.shape.inside) t))
      ((pair_term h t (Layout.constant h 0)).succ h) (Layout.constant h 0)
    convert m using 1
    funext u
    by_cases b : L.live (L.target r (i u))
    · simp only [slots,Position.child,dite_eq_left b,Option.map_some,Position.mark]
      unfold live target Program.raw at b
      rw [ite_eq_left b]
      rfl
    · simp only [slots,Position.child,dite_eq_right b,Option.map_none,Position.mark]
      unfold live target Program.raw at b
      rw [ite_eq_right b]

theorem address_mem (h : TransitiveZF N) : address q ∈ addresses N := by
  refine ZFSet.pair_mem_prod.mpr ⟨code_mem h q.program.inside,
    mem_internalPower.mpr ⟨?_,?_⟩⟩
  · apply omegaGraph_of_term h
    have i := (first N 0).num h
    have a := Layout.branch (Layout.eq_term h i 0) (Layout.constant h (q.gate+1))
      (child_term q h (Layout.back_term h i))
    convert a using 1
    funext u
    change nat (slots q (num (u 0))) = nat
      (if num (u 0) = 0 then q.gate+1 else slots q (num (u 0) - 1 + 1))
    cases num (u 0) <;> simp [slots]
  · intro z hz
    obtain ⟨j,rfl⟩ := mem_omegaGraph.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨nat_mem_omega j,nat_mem_omega _⟩

variable (d : System N W v R)

noncomputable def gateSet (p : V) (j : ℕ) :=
  ZFSet.sep (fun x => ZFSet.pair (ZFSet.pair p (nat j)) x ∈ Program.gateLedger d) d.B

noncomputable def lookup (p : V) (j : ℕ) := d.chooseIn d.labels_mem (gateSet d p j)

theorem gate_term {k} {p : Env k → V} {j : Env k → ℕ} (hp : Term N p) (hj : Number N j) :
    Term N fun u => gateSet d (p u) (j u) := by
  apply (Term.param d.labels_mem).comprehend d.model
  exact (((hp.pair hj d.model).weaken.pair (first N k) d.model).mem
    (Term.param (Program.gateLedger_mem d)))

theorem lookup_term {k} {p : Env k → V} {j : Env k → ℕ} (hp : Term N p) (hj : Number N j) :
    Term N fun u => lookup d (p u) (j u) :=
  d.chooseIn_term d.labels_mem (gate_term d hp hj)

theorem at_gate : lookup d q.program.raw q.gate = (Position.label d q).val := by
  have m := (gate_term d (Term.param q.program.inside) (Layout.constant d.model q.gate)).closed
    Fin.elim0 (fun i => Fin.elim0 i)
  have eq := Program.gateLookup d q.program q.gate ((by decide : 2 ≤ 3).trans q.query)
  exact (eq _).mp (ZFSet.mem_sep.mp (d.chooseIn_mem d.labels_mem m
    (fun _ e => (ZFSet.mem_sep.mp e).1)
    ⟨_,ZFSet.mem_sep.mpr ⟨(Position.label d q).property,(eq _).mpr rfl⟩⟩)).2

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.GroundMass
