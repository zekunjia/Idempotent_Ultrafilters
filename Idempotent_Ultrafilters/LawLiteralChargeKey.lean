module

public import Idempotent_Ultrafilters.LawLiteralListing
public import Idempotent_Ultrafilters.MassTableGround
public import Idempotent_Ultrafilters.LawProgramLedger

/-! # Ground coordinates for seed bits and translated literal terms -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.LiteralCharge

open ForcingName Set MeasureTheory Filter Words Law.Orbit Collapse RelativeL
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

open Circuit

set_option synthInstance.maxSize 512

abbrev Index (N : Set V) := ℕ ⊕ Member (masks N) × Position N

/-- Literal positions are addressed by their actual compiled program
and gate, independently of any external enumeration. -/
noncomputable def key : Index N → V
  | .inl n => nat n
  | .inr (g,p) => ZFSet.pair g.val (ZFSet.pair p.program.raw (nat p.gate))

noncomputable def keys (N : Set V) := ZFSet.prod (pool N) ZFSet.omega

theorem keys_mem (h : TransitiveZF N) : keys N ∈ N :=
  ((Term.param (pool_mem h)).product (Term.param h.infinity) h).closed Fin.elim0
    (fun i => Fin.elim0 i)

theorem key_mem (h : TransitiveZF N) (i : Index N) : key i ∈ coords N (keys N) := by
  rcases i with i|⟨g,p⟩
  · exact nat_coords _ _ _
  · exact pair_coords g.property
      (ZFSet.pair_mem_prod.mpr ⟨code_mem h p.program.inside,nat_mem_omega _⟩)

def Supports (P : Finset (Index N)) (p : V) :=
  ∀ z, z ∈ p ↔ z ∈ key '' (P : Set (Index N))

theorem support (h : TransitiveZF N) (P : Finset (Index N)) :
    ∃ p ∈ world N (keys N), Supports P p := by
  have s : ∀ z ∈ key '' (P : Set (Index N)), z ∈ coords N (keys N) := by
    rintro _ ⟨i,_,rfl⟩
    exact key_mem h i
  have m := coords_mem h (keys_mem h)
  obtain ⟨p,mp,eq⟩ := finite_collection h (P.finite_toSet.image key)
    (fun z hz => h.transitive m (s z hz))
  exact ⟨p,mem_internalPower.mpr ⟨mp,fun z hz => s z ((eq z).mp hz)⟩,eq⟩

variable (d : System N W v R)

noncomputable def view : Index N → d.TableIndex
  | .inl n => .inl n
  | .inr (g,p) => .inr (g,Position.label d p)

noncomputable def bit (i : Index N) := d.tableBit (view d i)

/-- The numerical and pair cases are disjoint. Only the latter reads
the ground ledger of gate labels. -/
def Reads (a z : V) : Prop :=
  (a ∈ ZFSet.omega ∧ z = a) ∨
    (a ∉ ZFSet.omega ∧ z = ZFSet.pair (leftPart a) (rightPart z) ∧
      ZFSet.pair (rightPart a) (rightPart z) ∈ Program.gateLedger d)

theorem reads_key (i : Index N) (z : V) :
    Reads d (key i) z ↔ z = d.tableKey (view d i) := by
  rcases i with n|⟨g,p⟩
  · simp [Reads,key,nat_mem_omega,view,System.tableKey]
  · have u := Program.gateLookup d p.program p.gate
      (le_trans (by decide : 2 ≤ 3) p.query)
    simp only [Reads,key,pair_not_omega,false_and,false_or,not_false_eq_true,true_and,
      leftPart_pair,rightPart_pair,u,view,System.tableKey,Position.label]
    exact ⟨fun ⟨e,b⟩ => e.trans (congrArg (ZFSet.pair g.val) b), by
      rintro rfl
      simp⟩

theorem reads_def {k : ℕ} {a z : Env k → V} (ha : Term N a) (hz : Term N z) :
    Definable N fun u => Reads d (a u) (z u) := by
  have n := ha.mem (Term.param d.model.infinity)
  have y := hz.rightPart d.model
  have p := (ha.leftPart d.model).pair y d.model
  have q := (ha.rightPart d.model).pair y d.model
  exact (n.and (hz.eq ha)).or (n.neg.and ((hz.eq p).and
    (q.mem (Term.param (Program.gateLedger_mem d)))))

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.LiteralCharge
