module

public import Idempotent_Ultrafilters.InnerSchemes

/-! # Parameters for finite syntax and set relations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

variable {K : Set V} {k : ℕ}

class IncludesNumbers (K : Set V) : Prop where
  omega : ZFSet.omega ∈ K
  small : ∀ n, nat n ∈ K

theorem Expr.omega (h : TransitiveZF M) [IncludesNumbers K] :
    Expr M K (fun _ : Env k => ZFSet.omega) :=
  Expr.param ⟨h.infinity,IncludesNumbers.omega⟩

theorem Expr.numeral (h : TransitiveZF M) [IncludesNumbers K] (n : ℕ) :
    Expr M K (fun _ : Env k => nat n) :=
  Expr.param ⟨nat_mem_model h n,IncludesNumbers.small n⟩

theorem Expr.relation {r x y : Env k → V} (hr : Expr M K r)
    (hx : Expr M K x) (hy : Expr M K y) (h : TransitiveZF M) :
    Named M K (fun v => ZFSet.pair (x v) (y v) ∈ r v) :=
  (hx.pair hy h).mem hr

end Idempotent_Ultrafilters.Universe
