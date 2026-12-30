module

public import Idempotent_Ultrafilters.LawLiteralCompile

/-! # A literal tree that cannot be a native query term

A native query exposes all strict query descendants as children with
their own global addresses. In the three-node chain here slot 1 is
present below child 0, but absent at the root.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout

open ForcingName
open scoped Classical

variable {N : Set V}

private def chain (i j : ℕ) :=
  if j = 0 then (if i ≤ 2 then 3 else 0) else if j = i+1 then i+1 else 3

private theorem inside_chain (h : TransitiveZF N) : code chain ∈ N := by
  have c : Term N fun _ : Env 0 => code chain := by
    apply Term.graph_by h
    apply Term.graph_by h
    have i := ((first N 0).num h).lift
    have j := (first N 1).num h
    have eq := (j.eq (i.succ h)).congr (Q := fun u => num (u 0) = num (drop u 0) + 1)
      fun _ _ => nat_inj.eq_iff
    exact branch (eq_term h j 0)
      (branch (Diagonal.le i (constant h 2)) (constant h 3) (constant h 0))
      (branch eq (i.succ h) (constant h 3))
  exact c.closed Fin.elim0 (fun i => Fin.elim0 i)

private theorem chain_wf : WellFounded (edge (code chain)) := by
  apply Subrelation.wf _ (measure (fun i : ℕ => 3 - i)).wf
  rintro j i ⟨t,m,rfl⟩
  change 3 - port (code chain) i m < 3 - i
  simp [opcode,port,code,chain] at t ⊢
  split at t <;> split <;> omega

private noncomputable def exampleLayout (h : TransitiveZF N) : Layout N :=
  let p : Program N := ⟨chain,inside_chain h,chain_wf,by simp [opcode,code,chain]⟩
  ⟨p,p,p⟩

theorem native_children {s t u : Law.Term} {j k : ℕ} (h : s ∈ System.GroundTerms N)
    (a : s.child j = some t) (b : t.child k = some u) : s.child k = some u := by
  obtain ⟨P,i,_,rfl⟩ := h
  rw [P.tree_child] at a
  split at a
  · rename_i hj
    obtain rfl := Option.some.inj a
    rw [P.tree_child] at b
    split at b
    · rename_i hk
      have x : P.below i k := ⟨hk.1.trans hj.1,hk.2⟩
      rw [P.tree_child,ite_eq_left x,b]
    · contradiction
  · contradiction

theorem exists_non_native (h : TransitiveZF N) :
    ∃ L : Layout N, L.live 0 ∧ L.tree 0 ∉ System.GroundTerms N := by
  let L := exampleLayout h
  have live_at (i : ℕ) : L.live i ↔ i ≤ 2 := by
    simp [L,live,exampleLayout,opcode,Program.raw,code,chain]
    split <;> omega
  have target_at (i j : ℕ) : L.target i j = if j = i then i+1 else 3 := by
    simp [L,target,exampleLayout,port,Program.raw,code,chain]
  have a : L.live 0 := (live_at 0).mpr (by decide)
  have b : L.live 1 := (live_at 1).mpr (by decide)
  have c : (L.tree 0).child 0 = some (L.tree 1) := by
    rw [L.child a]
    simp [target_at,live_at]
  have d : (L.tree 1).child 1 = some (L.tree 2) := by
    rw [L.child b]
    simp [target_at,live_at]
  refine ⟨L,a,fun m => ?_⟩
  have e := native_children m c d
  rw [L.child a] at e
  simp [target_at,live_at] at e

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout
