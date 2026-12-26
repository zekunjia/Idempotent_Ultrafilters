module

public import Idempotent_Ultrafilters.FcFiniteTestList
public import Idempotent_Ultrafilters.NumericalTableList

/-! # Closed presentations of the finite numerical basis -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Tables

def fcBase : Fc.Form [] := FiniteTest.fcList tests

def lambdaBase : Form [] := FiniteTest.lambdaList tests

theorem standard_fcBase (e : Fc.Env []) : fcBase.holds e :=
  (FiniteTest.standard_fcList tests e).mpr standard_tests

theorem standard_lambdaBase : lambdaBase.holds () :=
  (FiniteTest.standard_lambdaList tests).mpr standard_tests

theorem holds_fcBase {rules : Fc.ArithmeticRules} (C : Fc.Henkin.Chain rules) :
    C.Holds C.emptyAssignment fcBase ↔ Base C.carrier :=
  (FiniteTest.holds_fcList C tests).trans (valid_tests C.carrier)

theorem holds_lambdaBase {rules : ArithmeticRules} (C : Chain rules) :
    C.Holds C.emptyAssignment lambdaBase ↔ Base C.frameCarrier :=
  (FiniteTest.holds_lambdaList C tests).trans (valid_tests C.frameCarrier)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Tables
