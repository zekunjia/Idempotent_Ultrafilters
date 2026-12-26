module

public import Idempotent_Ultrafilters.FcOpposite
public import Idempotent_Ultrafilters.NumericalSatProjection

/-! # From combinator freeness and satisfaction to the numerical frame hypotheses -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin.Chain

theorem Framed.frameFree {rules : ArithmeticRules} {C : Chain rules} {indexed : Bool}
    (d : C.Framed indexed) [d.model.SyntaxLaws] {u : Elem C F}
    (hu : C.Free u) (hs : d.model.SatAll) : d.model.Free u :=
  ⟨⟨d.model.project_of_sat hs⟩,(d.tests hu).opposite⟩

variable {C : Chain} {u : Elem C F}

theorem Free.frameFree (hu : C.Free u) (hs : C.frame.SatAll) : C.frame.Free u :=
  C.indexedFrame.frameFree hu hs

end Idempotent_Ultrafilters.Higher.Fc.Henkin.Chain
