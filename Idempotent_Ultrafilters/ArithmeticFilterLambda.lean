module

public import Idempotent_Ultrafilters.ArithmeticFilterLaws
public import Idempotent_Ultrafilters.LambdaSKResults

/-! # A single zero-set filter sentence for three sorts and for finite types -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

open Henkin PRCode

/-- Upward closure and extensional membership, intersection for any
representative, exclusive complementation, unboundedness and invariance
under bounded changes. The input functions have no range hypothesis. -/
def filterBody : Form [R,R,R,F] :=
  let x : Term [R,R,R,F] R := .var (.succ (.succ .zero))
  let y : Term [R,R,R,F] R := .var (.succ .zero)
  let z : Term [R,R,R,F] R := .var .zero
  let u : Term [R,R,R,F] F := .var (.succ (.succ (.succ .zero)))
  let Z : Term [R,R,R,F] R → Form [N,R,R,R,F] := fun a =>
    Form.eq (a.wk.app (.var .zero)) .zero
  let gt : Form [N,N,R,R,R,F] := greater (.var .zero) (.var (.succ .zero))
  .and (.imp (.all N (.imp (Z x) (Z y))) (.imp (mem u x) (mem u y))) <|
  .and (.imp (.all N ((Z x).iff (Z y))) ((mem u x).iff (mem u y))) <|
  .and (.imp (.all N ((Z z).iff (.and (Z x) (Z y))))
    (.imp (mem u x) (.imp (mem u y) (mem u z)))) <|
  .and (.imp (.all N ((Z x).iff (Z y).neg)) ((mem u x).iff (mem u y).neg)) <|
  .and (.imp (mem u x) (.all N (.ex N (.and gt (.eq (x.wk.wk.app (.var .zero)) .zero))))) <|
  .all N (.imp (.all N (.imp gt
    ((Form.eq (x.wk.wk.app (.var .zero)) .zero).iff
      (.eq (y.wk.wk.app (.var .zero)) .zero)))) ((mem u.wk x.wk).iff (mem u.wk y.wk)))

def filterSentence : Form [] :=
  .all F (.imp (free (.var .zero)) (.all R (.all R (.all R filterBody))))

theorem Henkin.Chain.Framed.filter_body {rules : ArithmeticRules} {C : Chain rules}
    {indexed : Bool} (d : C.Framed indexed) (u : Thread C.tower F)
    (x y z : Thread C.tower R) (e : Assignment C.tower []) :
    C.Holds (Assignment.cons z (Assignment.cons y (Assignment.cons x (Assignment.cons u e))))
      filterBody ↔ d.model.FilterMatrix (embed C u) (embed C x) (embed C y) (embed C z)
        (embed C (σ := N)) := by
  simp only [filterBody,mem,greater,Chain.holds_iff,Chain.holds_neg,Chain.holds_and,
    Chain.holds_imp,Chain.holds_all,Chain.holds_ex,Chain.holds_eq]
  rfl

theorem Henkin.Chain.Framed.filter_sentence {rules : ArithmeticRules} {C : Chain rules}
    {indexed : Bool} (d : C.Framed indexed) (e : Assignment C.tower []) :
    C.Holds e filterSentence := by
  simp only [filterSentence,Chain.holds_all,Chain.holds_imp]
  intro u m x y z
  exact (d.filter_body u x y z e).mpr ((d.tests (Chain.free_of_holds m)).matrix
    (embed_surjective C N) (embed C x) (embed C y) (embed C z))

theorem filter_from_base : Bare [Tables.lambdaBase] filterSentence := by
  apply (allLogic .recursion).complete
  intro C e prem
  have he : @e = @Chain.emptyAssignment .recursion C := by
    funext σ v
    exact nomatch v
  subst e
  exact (Chain.basicLaws ((Tables.holds_lambdaBase C).mp
    (prem _ (List.mem_cons_self ..)))).filter_sentence _

theorem filter_derivation : Bare [] (filterSentence.expand language) :=
  Vocabulary.discharge (filter_from_base.expand language)
    (Vocabulary.lambda_base Vocabulary.labels_tree.toWordOps)

theorem SK.filter_laws : SK.Derive [] (SK.present filterSentence) :=
  SK.compile filter_derivation

theorem Strict.filter_laws : Strict.Derive [] (Strict.present filterSentence) := by
  refine (SK.common_strength (by simp [Strict.SmallCtx]) ?_).mpr SK.filter_laws
  refine ⟨Or.inr (Or.inr rfl),Low.free_local _,Or.inr (Or.inl rfl),
    Or.inr (Or.inl rfl),Or.inr (Or.inl rfl),?_⟩
  simp [filterBody,Form.iff,Form.neg,mem,greater,Low.LocalForm,Small]

end Idempotent_Ultrafilters.Higher.Lambda
