module

public import Idempotent_Ultrafilters.ArithmeticBaireColumns
public import Idempotent_Ultrafilters.ArithmeticBaireSound

/-! # Simultaneous representation of the three open predicates -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace Henkin.BaireScheme

open Chain

variable {rules : ArithmeticRules} {C : Chain rules} {idx : Bool}
  (v : C.Framed idx) (e : Assignment C.tower Γ)

include v in
theorem realize {p : Form (N::R::Γ)}
    (baire : v.model.Baire (fun i X => C.Holds (input e i X) p) true) :
    C.Holds e (statement p) := by
  obtain ⟨A,B,D,a,b,d,u,w,r,j,k,h,s⟩ := baire
  obtain ⟨x,hx,rfl⟩ := columns v a
  obtain ⟨y,hy,rfl⟩ := columns v b
  obtain ⟨z,hz,rfl⟩ := columns v d
  rw [statement,holds_ex]
  refine ⟨x,holds_ex.mpr ⟨y,holds_ex.mpr ⟨z,?_⟩⟩⟩
  simp only [holds_and,v.holds_isSet,holds_upwards v,holds_dense v,holds_separate v,holds_sound v]
  refine ⟨hx,hy,hz,u,w,r,j,k rfl,?_,s⟩
  intro i p
  obtain ⟨q,g,t⟩ := h i p
  exact ⟨q,g,.inl t⟩

end Henkin.BaireScheme

end Idempotent_Ultrafilters.Higher.Lambda
