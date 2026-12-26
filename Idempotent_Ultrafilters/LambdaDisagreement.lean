module

public import Idempotent_Ultrafilters.LambdaInvariance
public import Idempotent_Ultrafilters.LambdaRegions
public import Idempotent_Ultrafilters.LambdaFrame

/-!
# Disagreement on a binary sequence

The witness and its binary range restriction are part of the object
formula. The truth lemma allows the tested formula to contain arbitrary
parameters from the original context.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ : Ctx} {C : Chain}

def isSet (x : Term Γ R) : Form Γ :=
  .all N (.eq (.app (.app (.bin Primrec.nat_sub) (.app x.wk (.var .zero)))
    (.succ .zero)) .zero)

def disagreement (u : Term Γ F) (p : Form (R::Γ)) : Form Γ :=
  .ex R (.and (isSet (.var .zero)) (Form.neg ((mem u.wk (.var .zero)).iff p)))

theorem Chain.Framed.holds_isSet {rules : ArithmeticRules} {C : Chain rules} {indexed : Bool}
    (d : C.Framed indexed) (e : Assignment C.tower Γ) (x : Term Γ R) :
    C.Holds e (isSet x) ↔ d.model.Bits (C.val e x) := by
  rw [isSet,Chain.holds_all]
  have atIndex (i : Thread C.tower N) :
      C.Holds (Assignment.cons i e)
        (.eq (.app (.app (.bin Primrec.nat_sub) (.app x.wk (.var .zero)))
          (.succ .zero)) .zero) ↔
        d.model.LE (apply C (C.val e x) (embed C i)) (C.succ C.zero) := by
    rw [Chain.holds_eq,Chain.val_app,Chain.val_app,Chain.val_bin,Chain.val_app,
      Chain.val_wk,Chain.val_succ,Chain.val_zero]
    rfl
  simp only [atIndex]
  refine ⟨fun h i => ?_, fun h a => h (embed C a)⟩
  obtain ⟨a, rfl⟩ := embed_surjective C N i
  exact h a

theorem holds_isSet (e : Assignment C.tower Γ) (x : Term Γ R) :
    C.Holds e (isSet x) ↔ C.frame.Bits (C.val e x) :=
  C.indexedFrame.holds_isSet e x

theorem Chain.Framed.holds_disagreement {rules : ArithmeticRules} {C : Chain rules}
    {indexed : Bool} (d : C.Framed indexed) (e : Assignment C.tower Γ)
    (u : Term Γ F) (p : Form (R::Γ)) :
    C.Holds e (disagreement u p) ↔ ∃ X : Elem C R, d.model.Bits X ∧
      ¬ (apply C (C.val e u) X = C.zero ↔ C.Holds (Assignment.cons (repr C X) e) p) := by
  rw [disagreement,Chain.holds_ex]
  simp only [Chain.holds_and,d.holds_isSet,Chain.holds_neg,Chain.holds_iff,mem,Chain.holds_eq,
    Chain.val_app,Chain.val_wk,Chain.val_zero]
  change (∃ x : Thread C.tower R, d.model.Bits (embed C x) ∧
    ¬ (apply C (C.val e u) (embed C x) = C.zero ↔ C.Holds (Assignment.cons x e) p)) ↔ _
  constructor
  · rintro ⟨x,hx,h⟩
    refine ⟨_,hx,fun d => h (d.trans ?_)⟩
    exact Chain.holds_congr (Chain.cons_congr (fun _ => rfl) (embed_repr C _)) p
  · rintro ⟨X,hX,h⟩
    exact ⟨repr C X,by rw [embed_repr]; exact hX,by rw [embed_repr]; exact h⟩

theorem holds_disagreement (e : Assignment C.tower Γ) (u : Term Γ F) (p : Form (R::Γ)) :
    C.Holds e (disagreement u p) ↔ ∃ X : Elem C R, C.frame.Bits X ∧
      ¬ (apply C (C.val e u) X = C.zero ↔ C.Holds (Assignment.cons (repr C X) e) p) :=
  C.indexedFrame.holds_disagreement e u p

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
