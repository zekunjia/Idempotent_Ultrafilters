module

public import Idempotent_Ultrafilters.DyadicCompact
public import Idempotent_Ultrafilters.UniverseSearchTree

/-! # A real code for relative closedness -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Dyadic

open ForcingName Track

variable {M N : Set V} {K : Mixed.Family}

def agrees (c : ℕ) (X : Set ℕ) :=
  ∀ i < size c, i ∈ X ↔ entry c i = 1

private theorem agrees_def (h : TransitiveZF M) {k : ℕ} {a : Env k → ℕ}
    {x : Env k → Set ℕ} (ha : Number M a) (hx : RealTerm M x) :
    Definable M fun v => agrees (a v) (x v) := by
  unfold agrees
  apply allNat h
  have j := (first M k).num h
  apply ((j.mem (size_def h ha.lift)).congr fun _ _ => nat_mem).imp
  exact (FilterTest.digit j hx.weaken).iff
    (((entry_def h ha.lift j).eq (Term.param (nat_mem_model h 1))).congr fun _ _ => nat_inj.eq_iff)

def tree (K : Mixed.Family) := {c | ∃ X ∈ K, agrees c X}

theorem tree_mem (h : TransitiveZF M) (a : Closed M K) : tree K ∈ reals M := by
  have t : Definable M fun v : Env 1 => num (v 0) ∈ tree K := by
    have z : Definable M fun v : Env 1 =>
        ∃ X ∈ reals M, X ∈ K ∧ agrees (num (v 0)) X := by
      apply exReal h
      have x := (first M 1).toReal h
      exact ((x.mem (Term.param a.1)).congr fun _ _ => mem_family).and
        (agrees_def h ((first M 0).num h).lift x)
    exact z.congr fun _ _ => ⟨fun ⟨X,_,e⟩ => ⟨X,e⟩,
      fun ⟨X,m,e⟩ => ⟨X,a.2.1 m,m,e⟩⟩
  exact (realAbstraction h (fun _ : Env 0 => fun n => n ∈ tree K) t).closed Fin.elim0
    (fun i => Fin.elim0 i)

theorem Closed.transfer (a : Closed M K) (h : TransitiveZF M) (hn : TransitiveZF N)
    (same : reals M = reals N) : Closed N K := by
  classical
  refine ⟨?_,same ▸ a.2.1,fun X m => a.2.2 X (same.symm ▸ m)⟩
  let P (X : Set ℕ) := ∀ c, agrees c X → c ∈ tree K
  have e : K = {X ∈ reals N | P X} := by
    ext X
    constructor
    · exact fun m => ⟨same ▸ a.2.1 m,fun _ t => ⟨X,m,t⟩⟩
    · rintro ⟨m,p⟩
      apply a.2.2 X (same.symm ▸ m)
      intro n
      obtain ⟨c,sz,hc⟩ := node_exists (fun i => if i ∈ X then 1 else 0) n
      have ax : agrees c X := by
        intro i lt
        rw [hc i (sz ▸ lt)]
        simp
      obtain ⟨Y,my,ay⟩ := p c ax
      exact ⟨Y,my,fun i hi => (ay i (sz.symm ▸ hi)).trans (ax i (sz.symm ▸ hi)).symm⟩
  have mt : tree K ∈ reals N := same ▸ tree_mem h a
  rw [e]
  refine (Rel.familyAbstraction hn (fun _ : Env 0 => P) ?_).closed Fin.elim0 (fun i => Fin.elim0 i)
  unfold P
  apply allNat hn
  have c := (first N 1).num hn
  exact (agrees_def hn c ((first N 0).toReal hn).weaken).imp
    (FilterTest.digit c (Term.param (mem_reals.mp mt)))

end Idempotent_Ultrafilters.Universe.Dyadic
