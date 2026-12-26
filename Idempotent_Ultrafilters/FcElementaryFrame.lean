module

public import Idempotent_Ultrafilters.FcSatSyntax
public import Idempotent_Ultrafilters.FcOpposite
public import Idempotent_Ultrafilters.SatLaws

/-!
# The elementary combinator frame

Base tests suffice to construct the frame and to read truth tables.
The additional syntax tests are used to reason about the coded
operations, not to interpret the truth sentence itself.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin.Chain

variable {C : Chain .elementary}

theorem basicLaws (h : Lambda.Henkin.Tables.Base C.carrier) : C.Framed false where
  localRules _ := h
  fullRules := by simp
  positive x := h.positive x C.zero C.zero C.zero

def basicFrame (C : Chain .elementary) (h : Lambda.Henkin.Tables.Base C.carrier) :
    Lambda.Henkin.Frame false :=
  (basicLaws h).model

theorem Free.basicTests {u : Elem C F} (hu : C.Free u)
    (h : Lambda.Henkin.Tables.Base C.carrier) : (C.basicFrame h).FilterTests u :=
  (basicLaws h).tests hu

theorem basicSyntax (h : Lambda.Henkin.Tables.Base C.carrier)
    (g : Lambda.Henkin.Tables.Syntax C.carrier) : (C.basicFrame h).SyntaxLaws where
  laws _ := g

theorem holds_satisfies_basic {Γ : Ctx} {e : Assignment C.tower Γ}
    (h : Lambda.Henkin.Tables.Base C.carrier) (B T : Term Γ R) :
    C.Holds e (satisfies B T) ↔ (C.basicFrame h).Bits (C.val e T) ∧
      (C.basicFrame h).Clauses (fun n => apply C 0 N (C.val e B) n = C.zero) (C.val e T) :=
  (basicLaws h).holds_satisfies B T

theorem holds_truthSets_basic {e : Assignment C.tower []}
    (h : Lambda.Henkin.Tables.Base C.carrier) :
    C.Holds e truthSets ↔ (C.basicFrame h).SatAll :=
  (basicLaws h).holds_truthSets

end Idempotent_Ultrafilters.Higher.Fc.Henkin.Chain
