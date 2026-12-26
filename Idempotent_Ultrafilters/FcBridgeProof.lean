module

public import Idempotent_Ultrafilters.FcBridgeSymbols
public import Idempotent_Ultrafilters.FcIntoLambda
public import Idempotent_Ultrafilters.FcProgramAxioms
public import Idempotent_Ultrafilters.LambdaSKCompiler

/-! # Eliminating the finite program presentation from translated proofs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace IntoLambda
open Degree Ty
open scoped Lambda

noncomputable section

open Lambda.Henkin PRCode.Vocabulary Programs
variable {n : ℕ} {C : Chain .recursion}

def operations (C : Chain .recursion) : Ops C.Num where
  zero := C.zero
  succ := C.succ
  app := C.programs.run
  unary := (machines.carrier C).unary
  binary := (machines.carrier C).binary

theorem operations_valid (C : Chain .recursion) : Valid machines (operations C) := by
  intro n r x
  cases r with
  | zero => exact C.programs.run_zero x
  | succ => exact C.programs.run_succ x
  | get i => exact C.programs.run_get i x
  | comp p g => exact C.programs.run_comp p g x
  | start p g => exact C.programs.run_prec_zero p g x
  | step p g =>
    have a := C.programs.run_prec_succ p g (x 0) (Fin.tail x)
    rw [Fin.cons_self_tail] at a
    exact a
  | unary => rfl
  | binary => rfl

theorem value_maps (e : Assignment C.tower (context Γ)) :
    Maps (terms Γ) (operations C) (value e) where
  zero := rfl
  succ := value_succ e
  app := val_run C e
  unary := value_unary e
  binary := value_binary e

theorem formula_close (p : Form (ctx n))
    (h : ∀ d : Assignment C.tower (context (ctx n)), C.Holds d (formula p))
    (e : Assignment C.tower []) : C.Holds e (formula (close p)) := by
  induction n with
  | zero => exact h e
  | succ n ih =>
    exact ih (.all N p) fun d => Chain.holds_all.mpr fun x => h (Assignment.cons x d)

theorem formula_scheme {q : Form []} (h : Scheme machines q)
    (e : Assignment C.tower []) : C.Holds e (formula q) := by
  obtain ⟨n,r,rfl⟩ := h
  apply formula_close
  intro d
  apply Chain.holds_eq.mpr
  exact ((value_maps d).lhs r (params n)).trans
    ((operations_valid C r _).trans ((value_maps d).rhs machines r (params n)).symm)

/-- All closed proofs from the finite program presentation translate to
proofs from recursion alone. The input may use arbitrary arities, not
just programs appearing in a particular proof of a numerical test. -/
theorem eliminate {p : Form []} (d : Programs.Proves machines p) :
    Lambda.Bare [] (formula p) := by
  obtain ⟨H,h,f⟩ := d
  apply (allLogic .recursion).complete
  intro C e _
  apply Chain.proof (proof f)
  intro q hq
  obtain ⟨q,u,rfl⟩ := List.mem_map.mp hq
  exact formula_scheme (h q u) e

theorem subsystem {p : Form []} (d : Programs.Proves machines p) :
    Lambda.SK.Derive [] (Lambda.SK.translate (formula p)) :=
  Lambda.SK.compile (eliminate d)

end
end IntoLambda

end Idempotent_Ultrafilters.Higher.Fc
