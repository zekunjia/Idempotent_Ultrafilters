module

public import Idempotent_Ultrafilters.ArithmeticDegreeFormula
public import Idempotent_Ultrafilters.NumericalBits

/-! # Reading an abstract approximation in degree-two syntax -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace BaireScheme

open Chain
open Lambda.Henkin (Frame)

variable {rules : ArithmeticRules} {C : Chain rules} {idx : Bool}
  (v : C.Framed idx) (e : Assignment C.tower Γ)

include v in
theorem columns {Y : v.model.Num → v.model.Num → Prop} (d : Frame.Binary v.model Y) :
    ∃ t : Thread C.tower R, v.model.Bits (embed C t) ∧ v.model.column (embed C t) = Y := by
  obtain ⟨T,b,a⟩ := Frame.Numeric.bits (P := fun j => Y (v.model.left j) (v.model.right j))
    (d.on Frame.Poly.last.left Frame.Poly.last.right)
  obtain ⟨t,rfl⟩ := embed_surjective C R T
  refine ⟨t,b,?_⟩
  funext i z
  exact propext ((a _).trans (by simp))


def Matches (p : Form (N::R::Γ)) (P : v.model.Num → v.model.Real → Prop) :=
  ∀ (i : Thread C.tower N) (x : Thread C.tower R),
    C.Holds (Assignment.cons i (Assignment.cons x e)) p ↔ P (embed C i) (embed C x)

include v in
theorem realize {p : Form (N::R::Γ)} {P : v.model.Num → v.model.Real → Prop}
    (ok : Matches v e p P) (baire : v.model.Baire P true) :
    C.Holds e (statement p) := by
  obtain ⟨A,B,D,a,b,d,u,w,r,j,k,h,s⟩ := baire
  obtain ⟨x,hx,rfl⟩ := columns v a
  obtain ⟨y,hy,rfl⟩ := columns v b
  obtain ⟨z,hz,rfl⟩ := columns v d
  rw [statement,holds_ex]
  refine ⟨x,holds_ex.mpr ⟨y,holds_ex.mpr ⟨z,?_⟩⟩⟩
  simp only [holds_and,v.holds_bit,holds_upwards v,holds_dense v,holds_separate v]
  refine ⟨hx,hy,hz,u,w,r,j,k rfl,?_,?_⟩
  · intro i p
    obtain ⟨q,g,t⟩ := h i p
    exact ⟨q,g,.inl t⟩
  · rw [sound,holds_all]
    intro X
    rw [holds_imp,holds_imp,v.holds_bit,holds_all,holds_all]
    intro binary hit i
    have q := s (embed C X) binary (by
      erw [v.numbers.forall]
      intro m
      have a := hit m
      erw [holds_hits v,val_wk,val_wk] at a
      exact a) (embed C i)
    simp only [holds_imp,holds_and,holds_neg,holds_hits v,val_wk,holds_insert,ok i X]
    exact q

end BaireScheme

end Idempotent_Ultrafilters.Higher.Fc.Henkin
