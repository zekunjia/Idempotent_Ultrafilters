module

public import Idempotent_Ultrafilters.LambdaBaireUnion
public import Idempotent_Ultrafilters.SatOpCheck
public import Idempotent_Ultrafilters.SatIterations
public import Idempotent_Ultrafilters.NumericalSatProjection
public import Idempotent_Ultrafilters.LambdaEnrichedTable

/-! # Two-sided internal codes for satisfaction and bounded evaluations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool} {C : Frame indexed} {Γ Δ Θ : Ctx} {σ τ : Ty}

variable [C.SyntaxLaws] (h : C.SatAll)
include h

theorem SatAll.disjoint_queries [C.DomainLaws] (B : C.Real) :
    C.Baire (asserts B) true := by
  have u : C.Projects := ⟨C.project_of_sat h⟩
  exact (asserts_approx h.iterations u B).baire u

theorem SatAll.disjoint_trees [VarTree.Laws C] (c : C.Real) :
    C.Baire (fun n X => ∃ V, VarTree.AtHeight n c X V ∧ C.read V C.zero = C.zero) true := by
  have u : C.Projects := ⟨C.project_of_sat h⟩
  exact ((root_approx u h.iterations c).congr fun n X _ =>
    (VarTree.root_iff u h.iterations n c X).symm).baire u

theorem SatAll.binary_iteration (B : C.Real) (p : Internal.Truth.Expr) :
    ∃ t, C.Bits t ∧ (∀ z, C.column t C.zero z ↔ C.read B z = C.zero) ∧
      ∀ i z, C.column t (C.succ i) z ↔ C.run (fun j => C.read B j = C.zero) (C.column t i) p z := by
  have u : C.Projects := ⟨C.project_of_sat h⟩
  obtain ⟨Y,y,f,g⟩ := h.iterations.iterate u (B := fun j => C.read B j = C.zero)
    (Numeric.zero (Poly.read B Poly.last)) p
  obtain ⟨t,b,a⟩ := Numeric.bits (P := fun j => Y (C.left j) (C.right j))
    (y.on Poly.last.left Poly.last.right)
  have d : C.column t = Y := by
    funext i z
    apply propext
    exact (a _).trans (by simp)
  exact ⟨t,b,by rw [d]; exact f,by rw [d]; exact g⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
