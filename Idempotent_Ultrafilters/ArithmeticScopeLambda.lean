module

public import Idempotent_Ultrafilters.ArithmeticScopeTyped
public import Idempotent_Ultrafilters.SatIterations
public import Idempotent_Ultrafilters.NumericalSatProjection
public import Idempotent_Ultrafilters.LambdaRanked
public import Idempotent_Ultrafilters.LambdaDisagreement
public import Idempotent_Ultrafilters.NumericalTableSat
public import Idempotent_Ultrafilters.NumericalTableSyntax

/-! # Derivation of predicate iteration for arbitrary arithmetic terms and formulas -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Row

open Chain

/-- The input slots of the matrix are the argument, the function representing
the preceding binary row, and the original real. The current context contains
the argument, the row index, the table and the original real. -/
def previous : Term [N,N,R,R] R :=
  .lam (.app (.var (.succ (.succ (.succ .zero))))
    (pair (.var (.succ (.succ .zero))) (.var .zero)))

def replaceRow : Subst [N,R,R] [N,N,R,R]
  | _, .zero => .var .zero
  | _, .succ .zero => previous
  | _, .succ (.succ .zero) => .var (.succ (.succ (.succ .zero)))

def statement (p : Form [N,R,R]) : Form [] :=
  let t : Term [R,R] R := .var .zero
  let b : Term [R,R] R := .var (.succ .zero)
  let initial := (lookup t.wk .zero (.var .zero)).iff (.eq (.app b.wk (.var .zero)) .zero)
  let update := (lookup t.wk.wk (.succ (.var (.succ .zero))) (.var .zero)).iff
    (p.subst replaceRow)
  .all R (.ex R ((isSet t).and ((.all N initial : Form _).and (.all N (.all N update)))))

variable {C : Chain .recursion} {p : Form [N,R,R]}

theorem val_previous (v : C.Framed false) (e : Assignment C.tower [])
    (b t : Thread C.tower R) (i z : Thread C.tower N) (j : C.Num) :
    apply C (C.val (Assignment.cons z (Assignment.cons i (Assignment.cons t
      (Assignment.cons b e)))) previous) j =
      apply C (embed C t) (v.model.pair (embed C i) j) := by
  obtain ⟨w,rfl⟩ := embed_surjective C N j
  exact val_lam _ w

theorem eval_previous (v : C.Framed false) (e : Assignment C.tower [])
    (b t : Thread C.tower R) (i z : Thread C.tower N)
    (ht : v.model.Bits (embed C t))
    {u : Frame.Op v.model}
    (realizes : ∀ X : Elem C R, v.model.Bits X → ∀ j,
      u.eval (fun n => apply C X n = C.zero) j ↔ C.Holds (inputs b e j X) p) :
    C.Holds (Assignment.cons z (Assignment.cons i (Assignment.cons t
      (Assignment.cons b e)))) (p.subst replaceRow) ↔
    u.eval (v.model.column (embed C t) (embed C i)) (embed C z) := by
  let a : Assignment C.tower [N,N,R,R] := Assignment.cons z (Assignment.cons i (Assignment.cons t (Assignment.cons b e)))
  let X := C.val a previous
  have eq : (fun n => apply C X n = C.zero) = v.model.column (embed C t) (embed C i) := by
    funext n
    exact congrArg (· = C.zero) (val_previous v e b t i z n)
  have bits : v.model.Bits X := fun n => by
    change v.model.LE (apply C X n) _
    rw [show apply C X n = _ from val_previous v e b t i z n]
    exact ht _
  rw [holds_subst,← eq,realizes _ bits]
  apply holds_congr
  intro σ x
  cases x with
  | zero => exact (embed_repr C _).symm
  | succ x => cases x with
    | zero => exact (embed_repr C X).symm
    | succ x => cases x with
      | zero => rfl
      | succ x => nomatch x

theorem realize (v : C.Framed false) [v.model.SyntaxLaws] (ht : v.model.SatAll)
    (e : Assignment C.tower []) (a : Arithmetic p) : C.Holds e (statement p) := by
  have hu : v.model.Projects := ⟨v.model.project_of_sat ht⟩
  rw [statement,holds_all]
  intro b
  obtain ⟨u,w⟩ := (packed v b e).formula a
  obtain ⟨Y,y,first,step⟩ := u.iterate hu ht.iterations
    (A := fun z => apply C (embed C b) z = C.zero)
    (Frame.Numeric.zero (Frame.Poly.read (C := v.model) (embed C b) Frame.Poly.last))
  obtain ⟨T,bits,d⟩ := Frame.Numeric.bits
    (P := fun j => Y (v.model.left j) (v.model.right j))
    (y.on Frame.Poly.last.left Frame.Poly.last.right)
  obtain ⟨t,rfl⟩ := embed_surjective C R T
  have eq : v.model.column (embed C t) = Y := by
    funext i z
    exact propext ((d _).trans (by simp))
  rw [← eq] at first step
  rw [holds_ex]
  refine ⟨t,holds_and.mpr ⟨(v.holds_isSet _ _).mpr bits,holds_and.mpr ⟨?_,?_⟩⟩⟩
  · rw [holds_all]
    intro z
    rw [holds_iff,v.holds_lookup,holds_eq]
    exact first (embed C z)
  · rw [holds_all]
    intro i
    rw [holds_all]
    intro z
    rw [holds_iff,v.holds_lookup,val_succ]
    exact (step (embed C i) (embed C z)).trans (eval_previous v e b t i z bits w).symm

theorem from_tests (a : Arithmetic p) :
    Bare [Tables.lambdaBase,Tables.lambdaSyntax,truthSets] (statement p) := by
  apply (allLogic .recursion).complete
  intro (D : Chain .recursion) e h
  have he : @e = @D.emptyAssignment := by funext t x; cases x
  subst e
  have b := (Tables.holds_lambdaBase D).mp (h _ (by simp))
  have s := (Tables.holds_lambdaSyntax D).mp (h _ (by simp))
  let v := Chain.basicLaws b
  let : v.model.SyntaxLaws := ⟨fun _ => s⟩
  exact realize v (v.holds_truthSets.mp (h _ (by simp))) D.emptyAssignment a

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Row
