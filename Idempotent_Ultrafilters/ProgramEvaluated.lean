module

public import Idempotent_Ultrafilters.ProgramExpansion
public import Idempotent_Ultrafilters.LambdaFiniteTests

/-! # Numerical evaluation after program expansion in a deciding chain -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


open Lambda Lambda.Henkin

namespace Vocabulary

variable (V : Vocabulary) (C : Chain .recursion)

/-- Retain the domains and replace every numerical symbol by its selected
program on this chain. No identification of extensionally equal terms in
a nonstandard model is used in the definition. -/
noncomputable abbrev carrier : Carrier :=
  { C.frameCarrier with
    unary := fun p => C.programs.unary (V.oneCode p)
    binary := fun p => C.programs.binary (V.twoCode p) }

theorem implements : V.Implements (V.carrier C) C.programs :=
  ⟨rfl,rfl,fun _ => rfl,fun _ => rfl⟩

variable {Γ : Ctx} (e : Assignment C.tower Γ)

theorem expanded_value (v : ℕ → Term Γ N) (p : Pure) :
    C.val e ((p.fill v).expand V.expansion) =
      (V.carrier C).calc (fun i => C.val e ((v i).expand V.expansion)) p := by
  induction p with
  | var | zero => rfl
  | succ p ih => exact (Chain.val_succ _).trans (congrArg C.succ ih)
  | prim h p ih =>
    rw [Pure.fill,Term.expand,Term.expand,Chain.val_app,Chain.val_inject,ih]
    exact compile_val (C := C) (V.oneCode h) (v1 _)
  | bin h p q ih jh =>
    rw [Pure.fill,Term.expand,Term.expand,Term.expand,Chain.val_app,Chain.val_app,
      Chain.val_inject,ih,jh]
    exact compile_val (C := C) (V.twoCode h) (v2 _ _)

end Vocabulary

end Idempotent_Ultrafilters.Higher.PRCode
