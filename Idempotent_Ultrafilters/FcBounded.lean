module

public import Idempotent_Ultrafilters.FcBoundedSyntax
public import Idempotent_Ultrafilters.FcFrameFree
public import Idempotent_Ultrafilters.SatTreeAvoidance

/-!
# Bounded tree disagreement from satisfaction in the combinator calculus

The depth is quantified inside the sentence. The variable-height table
uses one bit for each address. Its acceptance agrees with the root value
of the internal iteration, to which the open approximation applies.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

open Lambda.Henkin (Frame)
open Lambda.Henkin.Frame.VarTree
open Chain

variable {Γ : Ctx}

section

variable {rules : ArithmeticRules} {C : Chain rules} {indexed : Bool}
  {e : Assignment C.tower Γ} (d : C.Framed indexed)

namespace VarTree

theorem holds_atHeight_in (h : Term Γ N) (c x v : Term Γ R) :
    C.Holds e (atHeight h c x v) ↔
      AtHeight (C := d.model) (C.val e h) (C.val e c) (C.val e x) (C.val e v) := by
  rw [atHeight,holds_and,d.holds_bit,holds_and]
  erw [AtHeight]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · rw [holds_all,d.numbers.forall]
    apply forall_congr'
    intro z
    rw [holds_imp,holds_eq,val_wk,holds_iff,holds_isZero,d.val_atNum (v.wk (u := N)),
      val_wk,holds_leafAt_in d,val_wk,val_wk]
    rfl
  · rw [holds_all,d.numbers.forall]
    apply forall_congr'
    intro z
    rw [holds_imp,d.holds_less,val_wk,holds_iff,holds_isZero,d.val_atNum (v.wk (u := N)),
      val_wk,holds_node_in d,val_wk,val_wk]
    rfl

theorem holds_bounded_in (h : Term Γ N) (c x : Term Γ R) :
    C.Holds e (bounded h c x) ↔
      ∃ v : d.model.Real,
        AtHeight (C := d.model) (C.val e h) (C.val e c) (C.val e x) v ∧
        d.model.read v d.model.zero = d.model.zero := by
  rw [bounded,holds_ex,d.reals.exists]
  apply exists_congr
  intro v
  rw [holds_and,holds_atHeight_in d,val_wk,val_wk,val_wk,holds_isZero]
  rfl

end VarTree

variable [d.model.SyntaxLaws] [Laws d.model]

theorem Chain.Framed.bounded_disagreement (hs : d.model.SatAll) {u : Term Γ F}
    (hu : C.Holds e (free u)) (c : Term Γ R) (h : Term Γ N) :
    C.Holds e (disagreement u (VarTree.bounded h.wk c.wk (.var .here))) := by
  have f := d.frameFree (free_of_holds hu) hs
  obtain ⟨X,b,no⟩ := hs.tree_disagreement f (C.val e h) (C.val e c)
  obtain ⟨x,rfl⟩ := d.reals X
  rw [d.holds_disagreement]
  refine ⟨x,b,?_⟩
  rw [VarTree.holds_bounded_in d,val_wk,val_wk]
  exact no

theorem Chain.Framed.trees {a : Assignment C.tower []} (hs : d.model.SatAll) :
    C.Holds a boundedTreeUniform := by
  simp only [boundedTreeUniform,holds_all,holds_imp]
  intro u c n hu
  exact d.bounded_disagreement hs hu (.var (.there .here)) (.var .here)

end

variable {C : Chain} {e : Assignment C.tower Γ}

namespace VarTree

theorem holds_atHeight (h : Term Γ N) (c x v : Term Γ R) :
    C.Holds e (atHeight h c x v) ↔
      AtHeight (C := C.frame) (C.val e h) (C.val e c) (C.val e x) (C.val e v) :=
  holds_atHeight_in C.indexedFrame h c x v

theorem holds_bounded (h : Term Γ N) (c x : Term Γ R) :
    C.Holds e (bounded h c x) ↔
      ∃ v : C.frame.Real,
        AtHeight (C := C.frame) (C.val e h) (C.val e c) (C.val e x) v ∧
        C.frame.read v C.frame.zero = C.frame.zero :=
  holds_bounded_in C.indexedFrame h c x

end VarTree

theorem bounded_disagreement (hs : C.frame.SatAll) {u : Term Γ F}
    (hu : C.Holds e (free u)) (c : Term Γ R) (h : Term Γ N) :
    C.Holds e (disagreement u (VarTree.bounded h.wk c.wk (.var .here))) :=
  C.indexedFrame.bounded_disagreement hs hu c h

theorem trees_from_satisfaction : Proves [truthSets] boundedTreeUniform := by
  apply complete
  intro D a prem
  exact D.indexedFrame.trees (holds_truthSets.mp (prem truthSets (by simp)))

end Idempotent_Ultrafilters.Higher.Fc.Henkin
