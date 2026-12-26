module

public import Idempotent_Ultrafilters.ArithmeticMinimalTerm
public import Idempotent_Ultrafilters.LambdaSKResults

/-!
# Term witnesses in the three-sort and combinatory presentations

The matrix is the one used by binary comprehension, *before* the outer
existential binder. Conversion through instantiation gives the actual
translated term, not just the translated existence assertion.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

open Search Henkin

variable {Γ : Ctx} {p : Form (N::Γ)}

theorem Minimal.matrix_numerical (a : Numerical p) : Numerical (Minimal.matrix p) :=
  .and (.all (.imp (.imp (.eq ..) .bot) (.eq ..)))
    (.all (.and (.imp (.eq ..) (a.subst _)) (.imp (a.subst _) (.eq ..))))

theorem Strict.binary_matrix (p : Form (N::Γ)) :
    present (binaryCA p) = Form.ex R (present (Minimal.matrix p)) := rfl

theorem SK.binary_matrix (p : Form (N::Γ)) :
    present (binaryCA p) = Form.ex R (present (Minimal.matrix p)) := rfl

theorem Strict.binary_witness (ctx : SmallCtx Γ) (m : Var Γ F) (a : Numerical p) :
    ∃ t : Term Γ R, Fit t ∧
      Derive [present (searches m)] ((present (Minimal.matrix p)).inst t) := by
  obtain ⟨x,_,h⟩ := Minimal.binary_recursion PRCode.language m a
  have sr : Small R := .inr (.inl rfl)
  have d := Low.conserve ctx (by
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact ⟨sr,⟨Or.inl rfl,trivial⟩,trivial⟩)
    (Low.numerical_local (((Minimal.matrix_numerical a).expand PRCode.language).subst _)) h
  exact ⟨reduce x,reduce_fit sr,.convert (normalize d) (normalizer.inst sr ((Minimal.matrix p).expand PRCode.language) x)⟩

theorem SK.binary_witness (m : Var Γ F) (a : Numerical p) :
    ∃ t : Term Γ R, Fit t ∧
      Derive [present (searches m)] ((present (Minimal.matrix p)).inst t) := by
  obtain ⟨x,_,h⟩ := Minimal.binary_recursion PRCode.language m a
  exact ⟨code x,code_fit _,.convert (compile h) (compiler.inst ((Minimal.matrix p).expand PRCode.language) x)⟩

end Idempotent_Ultrafilters.Higher.Lambda
