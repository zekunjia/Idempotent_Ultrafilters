module

public import Idempotent_Ultrafilters.ArithmeticScopeCompile
public import Idempotent_Ultrafilters.LambdaBaireInternal
public import Idempotent_Ultrafilters.SatTrim

/-! # A single primitive recursive sequence of formula numbers for every oracle -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Scope

open Internal

def numbers (p q : Truth.Expr) := SatLang.expand (transform p) (transform q start)

theorem numbers_pr (p q : Truth.Expr) : Primrec (numbers p q) :=
  SatLang.expand_pr (transform_pr p) (transform q start)

variable {C : Frame}

/-- The correctness assertion itself is an internal induction predicate.
The oracle and the satisfaction class need not be unique. -/
theorem numbers_correct (hu : C.Projects) {A : C.Num → Prop} {T : C.Real}
    (h : C.Clauses A T) (p q : Truth.Expr) {Y : C.Num → C.Num → Prop}
    (y : Binary C Y) (a : ∀ z, Y C.zero z ↔ C.run A A q z)
    (b : ∀ i z, Y (C.succ i) z ↔ C.run A (Y i) p z) (i : C.Num) :
    names T (C.unary (numbers_pr p q) i) (Y i) := by
  let P (j : C.Num) := names T (C.unary (numbers_pr p q) j) (Y j)
  have test : Numeric C [N] (fun e => P e.2) := by
    unfold P names
    apply Numeric.all hu
    exact (sat_test T (Poly.last.wk.unary (numbers_pr p q)) Poly.last).iff
      (y.on Poly.last.wk (Poly.last.rd (.const C.zero)))
  apply Numeric.induct (P := P) test _ _ i
  · unfold P
    rw [show C.unary (numbers_pr p q) C.zero = _ from
      expand_start C (transform_pr p) (transform q start),
      ← C.unary_numeral (transform_pr q)]
    exact fun s => (transform_eval h q (evalStart h) s).trans (a _).symm
  · intro j ih
    unfold P
    rw [show C.unary (numbers_pr p q) (C.succ j) = _ from
      expand_next C (transform_pr p) (transform q start) j]
    exact fun s => (transform_eval h p ih s).trans (b j _).symm

def address (p q : Truth.Expr) (i z : C.Num) :=
  let k := C.unary (numbers_pr p q) i
  C.pair k (C.trim k (C.single z))

theorem address_valid (p q : Truth.Expr) (i z : C.Num) :
    C.Valid (address (C := C) p q i z) := by
  simp only [Valid,address,left_pair,right_pair,trim_self]

theorem address_poly (p q : Truth.Expr) (z : C.Num) :
    Poly C [N] fun e => address (C := C) p q e.2 z :=
  let a := (Poly.last (Γ := []) (C := C)).unary (numbers_pr p q)
  a.pair (a.trim (.const _))

theorem address_iff (h : C.SatAll) (B X : C.Real) (p q : Truth.Expr)
    {Y : C.Num → C.Num → Prop} (y : Binary C Y)
    (a : ∀ z, Y C.zero z ↔ C.run (C.mixed B X) (C.mixed B X) q z)
    (b : ∀ i z, Y (C.succ i) z ↔ C.run (C.mixed B X) (Y i) p z) (i z : C.Num) :
    asserts B (address (C := C) p q i z) X ↔ Y i z := by
  have hu : C.Projects := ⟨C.project_of_sat h⟩
  have d {T} (t : C.Clauses (C.mixed B X) T) :
      C.satAt T (C.left (address (C := C) p q i z))
        (C.right (address (C := C) p q i z)) ↔ Y i z := by
    simp only [address,left_pair,right_pair,satAt,trim_self]
    exact (numbers_correct hu t p q y a b i).named_iff z
  constructor
  · rintro ⟨_,_,t,u⟩
    exact (d t).mp u
  · intro e
    obtain ⟨T,bt,t⟩ := h.iterations.satisfaction hu (A := C.mixed B X) (C.mixed_numeric B X)
    exact ⟨T,bt,t,(d t).mpr e⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Scope
