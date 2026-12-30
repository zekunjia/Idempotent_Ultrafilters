module

public import Idempotent_Ultrafilters.LawGroundWalk

/-! # Decoding the domain of a ground layout -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Ground

open ForcingName Set Words External
open scoped Classical

variable {N : Set V} {k : ℕ} {i j : Env k → ℕ} {F : External.Family}

set_option synthInstance.maxSize 512

variable (L : Layout N)

noncomputable def move (x n : ℕ) :=
  if x = 0 then 0 else
    if L.live (L.target (x-1) n) then L.target (x-1) n + 1 else 0

theorem move_binary (h : TransitiveZF N) : Binary N (move L) := by
  intro k u v a b
  have t := port_term h (Term.param L.shape.inside) (back_term h a) b
  exact branch (eq_term h a 0) (constant h 0)
    (branch (Diagonal.le (constant h 3) (opcode_term h (Term.param L.shape.inside) t))
      (t.succ h) (constant h 0))

noncomputable def visit (r i : ℕ) := run (move L) (r+1) (Encoding.path i)

theorem visit_iff {r : ℕ} (p : L.live r) (i : ℕ) :
    (visit L r i = 0 ∧ entry (L.tree r) i = none) ∨
    ∃ j, visit L r i = j+1 ∧ L.live j ∧ entry (L.tree r) i = some (L.tree j) := by
  unfold visit entry
  induction Encoding.path i with
  | nil => exact .inr ⟨_,rfl,p,rfl⟩
  | cons n l ih =>
    rw [run,follow]
    rcases ih with ⟨a,b⟩|⟨j,a,b,d⟩
    · exact .inl (by simp [a,b,move])
    rw [a,d,Option.bind_some,child _ b]
    by_cases e : L.live (L.target j n)
    · exact .inr ⟨_,by simp [move,e],e,by simp [e]⟩
    · exact .inl (by simp [move,e])

theorem domain_mem (h : TransitiveZF N) {r : ℕ} (p : L.live r) :
    domain (L.tree r) ∈ reals N := by
  have y := run_internal h (move_binary L h) (constant h (r+1)) ((first N 0).num h)
  have t := (eq_term h y 0).neg
  apply mem_reals.mpr
  apply (realAbstraction h (fun _ : Env 0 => fun i => i ∈ domain (L.tree r)) ?_).closed
    Fin.elim0 (fun i => Fin.elim0 i)
  apply t.congr
  intro u _
  let i := num (u 0)
  change visit L r i ≠ 0 ↔ (entry (L.tree r) i).isSome = true
  rcases visit_iff L p i with ⟨a,b⟩|⟨j,a,_,b⟩ <;> simp [a,b]

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Ground
