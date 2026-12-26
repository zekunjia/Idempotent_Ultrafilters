module

public import Idempotent_Ultrafilters.ArithmeticBaireFixed
public import Idempotent_Ultrafilters.LambdaBaireInternal
public import Idempotent_Ultrafilters.ProgramQueryDerivation

/-! # Object-language disjoint codes for all valid satisfaction queries -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace Henkin.BaireScheme

open Chain

open PRCode PRCode.Vocabulary Frame

def query : Form [N,R,R] :=
  (isCode (.var .zero)).and (satisfied (.var (.succ (.succ .zero))) (.var (.succ .zero)) (.var .zero))

theorem query_realize {C : Chain .recursion} (v : C.Framed false)
    [v.model.SyntaxLaws] [v.model.DomainLaws]
    (t : v.model.SatAll) (e : Assignment C.tower [R]) :
    C.Holds e (statement query) := by
  have valid : Frame.Numeric v.model [N] (fun a => v.model.Valid a.2) :=
    Frame.Numeric.eq (Frame.Poly.last.left.binary Internal.SatLang.clip_pr Frame.Poly.last.right)
      Frame.Poly.last.right
  have ap := Frame.Approx.fixed (P := v.model.Valid) valid
  apply realize v
  apply Frame.Approx.baire _ ⟨v.model.project_of_sat t⟩
  apply (ap.conj (t.disjoint_queries (embed C (e .zero))).approx).congr
  intro i X _
  rw [query,holds_and,v.holds_isCode]
  have y : C.val (input e i X) (.var (.zero : Var [N,R,R] N)) = i := embed_repr C _
  rw [y]
  apply and_congr_right
  intro hi
  rw [v.holds_satisfied _ _ _ (y.symm ▸ hi)]
  change asserts (C := v.model) _ i X ↔ asserts (C := v.model) _
    (embed C (repr C i)) (embed C (repr C X))
  rw [embed_repr,embed_repr]
  rfl

theorem query_tests :
    Bare [Tables.lambdaBase,Tables.lambdaSyntax,Tables.lambdaDomain,truthSets]
      (close (statement query)) := by
  apply (allLogic .recursion).complete
  intro (C : Chain .recursion) e h
  have he : @e = @C.emptyAssignment := by funext t x; cases x
  subst e
  have b := (Tables.holds_lambdaBase C).mp (h _ (by simp))
  have s := (Tables.holds_lambdaSyntax C).mp (h _ (by simp))
  have d := (Tables.holds_lambdaDomain C).mp (h _ (by simp))
  let v := Chain.basicLaws b
  let _ : v.model.SyntaxLaws := Chain.basicSyntax b s
  let _ : v.model.DomainLaws := ⟨fun _ => d⟩
  exact universal (query_realize v (v.holds_truthSets.mp (h _ (by simp))))

theorem query_recursion {V : Vocabulary} (k : V.QueryOps) :
    Bare [truthSets.expand V.expansion] ((close (statement query)).expand V.expansion) := by
  have d := query_tests.expand V.expansion
  simp only [List.map_cons,List.map_nil] at d
  exact discharge (discharge (discharge d (lambda_base k.toWordOps))
    (lambda_syntax k.toSyntaxOps)) (lambda_domain k.toDomainOps)

end Henkin.BaireScheme

end Idempotent_Ultrafilters.Higher.Lambda
