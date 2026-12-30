module

public import Idempotent_Ultrafilters.LawGroundGates

/-! # All three layout tables belong to the coding model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Ground

open ForcingName Set Words External
open scoped Classical

variable {N : Set V} {k : ℕ} {i j : Env k → ℕ} {F : External.Family}

set_option synthInstance.maxSize 512

def domain (t : Law.Term) : Set ℕ := {a | (entry t a).isSome = true}

theorem shape_num (h : TransitiveZF N) {t : Env k → Law.Term} (m : Term N fun u => real (domain (t u)))
    (a : Number N i) (b : Number N j) :
    Number N fun u => shapeMatrix (t u) (i u) (j u) := by
  have p : Definable N fun u => (entry (t u) (i u)).isSome = true :=
    (a.mem m).congr fun _ _ => mem_real
  have e (t : Law.Term) (r n : ℕ) : shapeMatrix t r n =
      if n = 0 then (if (entry t r).isSome then 3 else 0) else Encoding.extend r (n-1) := by
    cases n <;> simp [shapeMatrix]
  simp only [e]
  exact branch (eq_term h b 0) (branch p (constant h 3) (constant h 0))
    (extend_term h a (back_term h b))

theorem dir_num (h : TransitiveZF N) (a : Number N i) (b : Number N j) :
    Number N fun u => directoryMatrix (i u) (j u) := by
  have e (r n : ℕ) : directoryMatrix r n =
      if r = 0 then (if n = 0 then 3 else 1)
      else if n = 0 then 0 else 4*(r-1)+4 := by
    cases r <;> cases n <;> simp [directoryMatrix,address]
  simp only [e]
  exact branch (eq_term h a 0) (branch (eq_term h b 0) (constant h 3) (constant h 1))
    (branch (eq_term h b 0) (constant h 0) (four h (back_term h a) 4))

theorem table (h : TransitiveZF N) (f : ℕ → ℕ → ℕ)
    (p : ∀ {x y : Env 2 → ℕ}, Number N x → Number N y →
      Number N fun u => f (x u) (y u)) : code f ∈ N := by
  suffices s : Term N fun _ : Env 0 => code f from s.closed Fin.elim0 (fun i => Fin.elim0 i)
  apply Term.graph_by h
  apply Term.graph_by h
  exact p ((first N 0).num h).lift ((first N 1).num h)

noncomputable def layout (h : TransitiveZF N) {t : Law.Term} (s : domain t ∈ reals N)
    (m : labels F ∈ N) : Layout N where
  shape := ⟨_,table h (shapeMatrix t) (shape_num (t := fun _ => t) h (Term.param (mem_reals.mp s))),shape_founded t,(shapeTable t).root⟩
  tests := ⟨_,table h (testsMatrix F) (matrix_num (f := fun _ => F) h (Term.param m)),tests_founded F,(testsTable F).root⟩
  directory := ⟨_,table h directoryMatrix (dir_num h),directory_founded,directoryTable.root⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Ground
