module

public import Idempotent_Ultrafilters.MassObserveJoint
public import Idempotent_Ultrafilters.RawGather

/-! # Recognizing constant copies of a digit from the label sequence -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

open Words Law Law.Orbit

set_option synthInstance.maxSize 512
variable (d : System N W v R)

namespace ListAll

variable {d} (l : d.ListAll) (c : Word ≃ ℕ)

def Copy (j i k : ℕ) : Prop := ∀ n,
  row N (coords N d.H) (l.pos j).val n = row N (coords N d.H) (l.pos i).val k

theorem copy_exists (i k : ℕ) : ∃ j, l.Copy j i k := by
  have e := (Visible.row d (l.pos i) k).event
  obtain ⟨a,ha,h⟩ := rows_exact d.model d.choice d.universe_mem d.hered d.labels_mem
    d.charge d.full _ (constant_mem d.model e.1) (fun _ => e)
  obtain ⟨j,hj⟩ := l.onto (origin d.model,⟨a,ha⟩)
  refine ⟨j,fun n => ?_⟩
  rw [pos,hj]
  exact (d.origin_eq ⟨a,ha⟩ n).trans (h n)

theorem copy_relation (k : ℕ) :
    ∃ B ∈ N, ∀ j i, ZFSet.pair (l.pos j).val (l.pos i).val ∈ B ↔ l.Copy j i k := by
  let R (a b : V) := ∀ n, row N (coords N d.H) a n = row N (coords N d.H) b k
  have t : Definable N fun u : Env 2 => R (u 0) (u 1) := by
    unfold R
    apply allNat d.model
    have p := Term.param (n := 3) (coords_mem d.model d.universe_mem)
    exact (row_term d.model p (first N 1).weaken ((first N 2).num d.model)).eq
      (row_term d.model p (Term.var N (1 : Fin 2)).weaken (m := fun _ => k)
        (Term.param (nat_mem_model d.model k)))
  obtain ⟨B,mB,e⟩ := relation_set d.model d.labels_mem d.labels_mem (R := R) t
  refine ⟨B,mB,fun j i => ?_⟩
  rw [e]
  constructor
  · rintro ⟨a,_,b,_,p,r⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp r
    exact p
  · exact fun p => ⟨_,(l.pos j).property,_,(l.pos i).property,p,rfl⟩

theorem copy_trace (h : TransitiveZF W) (inc : N ⊆ W) (k : ℕ)
    {Z : Set ℕ} (mz : Z ∈ reals W) :
    {i | ∃ j ∈ Z, l.Copy j i k} ∈ reals W := by
  obtain ⟨B,mB,e⟩ := l.copy_relation k
  let a := omegaGraph fun j => (l.pos j).val
  have t : Definable W fun u : Env 1 =>
      ∃ j, nat j ∈ real Z ∧ ZFSet.pair (readAt a j) (readAt a (num (u 0))) ∈ B := by
    apply exNat h
    have p := (first W 1).num h
    have f : Term W (fun _ : Env 2 => a) := Term.param (l.available_pos h inc)
    exact (Term.mem p (Term.param (mem_reals.mp mz))).and
      ((Term.param (inc mB)).relation (f.readAt p h) (f.readAt ((first W 0).num h).lift h) h)
  obtain ⟨z,mz,ez⟩ := t.separate h h.infinity
  obtain ⟨Y,rfl⟩ := subset_omega_iff.mp (show z ⊆ ZFSet.omega from fun _ h => ((ez _).mp h).1)
  have eq : Y = {i | ∃ j ∈ Z, l.Copy j i k} := by
    ext i
    rw [← mem_real,ez,and_iff_right (nat_mem_omega i)]
    simp only [a,readAt_graph,num_nat,mem_real,e,mem_ofPred_eq]
  exact eq ▸ (mem_reals.mpr mz)

end ListAll

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
