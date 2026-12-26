module

public import Idempotent_Ultrafilters.SatSyntax
public import Idempotent_Ultrafilters.SatLaws

/-!
# The elementary lambda frame

The basic closed tests and the operations on the quotient suffice for
this interpretation. Reading the free-functional and truth-table
sentences does not require any additional numerical equation scheme.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain

variable {C : Chain .recursion}

theorem basicLaws (h : Tables.Base C.frameCarrier) : C.Framed false where
  localRules _ := h
  fullRules := by simp
  positive x := h.positive x C.zero C.zero C.zero

def basicFrame (C : Chain .recursion) (h : Tables.Base C.frameCarrier) : Frame false :=
  (basicLaws h).model

theorem Free.basicTests {u : Elem C F} (hu : C.Free u)
    (h : Tables.Base C.frameCarrier) : (C.basicFrame h).FilterTests u :=
  (basicLaws h).tests hu

theorem basicSyntax (h : Tables.Base C.frameCarrier)
    (g : Tables.Syntax C.frameCarrier) : (C.basicFrame h).SyntaxLaws where
  laws _ := g

theorem holds_satisfies_basic {Γ : Ctx} {e : Assignment C.tower Γ}
    (h : Tables.Base C.frameCarrier) (B T : Term Γ R) :
    C.Holds e (satisfies B T) ↔ (C.basicFrame h).Bits (C.val e T) ∧
      (C.basicFrame h).Clauses (fun n => apply C (C.val e B) n = C.zero) (C.val e T) :=
  (basicLaws h).holds_satisfies B T

theorem holds_truthSets_basic {e : Assignment C.tower []}
    (h : Tables.Base C.frameCarrier) :
    C.Holds e truthSets ↔ (C.basicFrame h).SatAll :=
  (basicLaws h).holds_truthSets

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain
