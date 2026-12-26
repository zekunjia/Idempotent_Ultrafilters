module

public import Idempotent_Ultrafilters.FcDegree
public import Idempotent_Ultrafilters.FcProof
public import Idempotent_Ultrafilters.LambdaBracket

/-!
# The scalar section and the missing degree-three combinators

Applying a functional to the constant real with value n gives a numerical
term. Abstracting n would make it a real. The ordinary typed bracket
uses two combinators outside the degree bound, and a recursive model
rules out any replacement bracket in the smaller language.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Degree

theorem missing_k :
    (kType Lambda.F Lambda.N).deg = 3 ∧
    ¬ ∃ t, embed t = kType Lambda.F Lambda.N :=
  ⟨rfl,fun h => (show ¬ (kType Lambda.F Lambda.N).deg ≤ 2 by decide) ((embed_iff _).mpr h)⟩

theorem missing_s :
    (sType Lambda.N Lambda.R Lambda.N).deg = 3 ∧
    ¬ ∃ t, embed t = sType Lambda.N Lambda.R Lambda.N :=
  ⟨rfl,fun h => (show ¬ (sType Lambda.N Lambda.R Lambda.N).deg ≤ 2 by decide)
    ((embed_iff _).mpr h)⟩

/-- In the unrestricted syntax this is the bracket S (K u) K. -/
def sectionTerm {Γ : Lambda.Ctx} (u : Lambda.Term Γ Lambda.F) : Lambda.Term Γ Lambda.R :=
  ((Lambda.Term.S Lambda.N Lambda.R Lambda.N).app
    ((Lambda.Term.K Lambda.F Lambda.N).app u)).app (.K Lambda.N Lambda.N)

theorem section_combinatory {Γ : Lambda.Ctx} {u : Lambda.Term Γ Lambda.F}
    (h : Lambda.Combinatory u) : Lambda.Combinatory (sectionTerm u) :=
  .app (.app (.S _ _ _) (.app (.K _ _) h)) (.K _ _)

theorem section_apply {Γ : Lambda.Ctx} (u : Lambda.Term Γ Lambda.F)
    (n : Lambda.Term Γ Lambda.N) (rules : Lambda.ArithmeticRules) :
    Lambda.Proof false [] (.eq ((sectionTerm u).app n)
      (u.app ((Lambda.Term.K Lambda.N Lambda.N).app n))) rules := by
  let k := (Lambda.Term.K Lambda.F Lambda.N).app u
  have d : Lambda.Proof false [] (Lambda.Equal Lambda.F (k.app n) u) rules :=
    .defining (.K u n)
  exact Lambda.Proof.trans (.defining (.S k (.K Lambda.N Lambda.N) n))
    (d.fn ((Lambda.Term.K Lambda.N Lambda.N).app n))

/-- The body itself uses just K on numbers. -/
def scalarBody : Term [N,F] N :=
  Term.atFun (.var (.there .here)) (Term.constant 0 (.var .here))

/-- A single binary-valued functional defeats every proposed real term. -/
theorem scalar_counterexample :
    ∃ u : Val F, (∀ x, (show ℕ from u x) ≤ 1) ∧ ∀ t : Term [F] R,
      ∃ n : ℕ, (t.eval (push (t := F) u emptyEnv)).val n ≠
        scalarBody.eval (push (t := N) n (push (t := F) u emptyEnv)) := by
  obtain ⟨u,b,d⟩ := no_scalar_section
  refine ⟨u,b,fun t => ?_⟩
  by_contra! h
  exact d ⟨t.eval (push (t := F) u emptyEnv),h⟩

theorem no_scalar_bracket (full : Bool) :
    ¬ ∃ t : Term [F] R, Proof full []
      (.eq ((t.wk (u := N)).atNum (.var .here)) scalarBody) := by
  rintro ⟨t,d⟩
  obtain ⟨u,_,bad⟩ := scalar_counterexample
  obtain ⟨n,ne⟩ := bad t
  let e : Env [F] := push (t := F) u emptyEnv
  have eq := d.sound (push (t := N) n e) (by simp [Models])
  have ev := congrArg (fun z : Val R => z.val n) (t.eval_wk (u := N) n e)
  exact ne (ev.symm.trans eq)

end Idempotent_Ultrafilters.Higher.Fc.Degree
