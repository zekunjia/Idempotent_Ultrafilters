module

public import Idempotent_Ultrafilters.FcArithmetic
public import Idempotent_Ultrafilters.FcTransport

/-!
# Scalar abstraction with degree-two combinators

Abstraction is possible for expressions built by numerical application,
including a low-arity parameter used as a function. The resulting term
uses only K and S in addition to the symbols of the original expression.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

open Ty Term

variable {Γ Δ : Ctx} {k : ℕ}

/-- A substitution need only preserve the numerical part of a context. -/
def NumericSub (ρ : Sub Γ Δ) : Prop :=
  ∀ {i : ℕ} (v : Var Γ (low i)), Numeric (ρ v)

theorem Numeric.substitute {x : Term Γ (low k)} (hx : Numeric x)
    {ρ : Sub Γ Δ} (e : NumericSub ρ) : Numeric (x.subst ρ) := by
  induction hx with
  | var v => exact e v
  | num n => exact .num n
  | prim => exact .prim
  | app _ _ ih jh => exact .app ih jh

theorem NumericSub.liftN {ρ : Sub Γ Δ} (e : NumericSub ρ) : NumericSub (lift (t := N) ρ) := by
  intro i v
  cases v with
  | here => exact .var .here
  | there v => exact (e v).wk

namespace SmallSearch

/-- A degree-one term realizing a numerical abstraction in the smaller language. -/
def Abstracts (x : Term (N::Γ) (low k)) :=
  ∃ f : Term Γ (low (k+1)), BasicProof [] (.eq (app 0 (low k) f.wk (.var .here)) x)

theorem abstract_const (x : Term Γ (low k)) : Abstracts x.wk :=
  ⟨constant 0 x,.defining (.const x.wk (.var .here))⟩

theorem abstract_var (v : Var (N::Γ) (low k)) : Abstracts (.var v) := by
  cases v with
  | there v => exact abstract_const (.var v)
  | here =>
    let g : Term Γ R := constant 0 (.num 0)
    refine ⟨dist (K 0 0) g,?_⟩
    exact (Proof.defining (.distribute (k := 0) (K 0 0) g.wk (.var .here))).trans
      (.defining (.const (.var .here) _))

theorem Abstracts.app {x : Term (N::Γ) (low (k+1))} {y : Term (N::Γ) N}
    (hx : Abstracts x) (hy : Abstracts y) : Abstracts (Term.app 0 (low k) x y) := by
  obtain ⟨f,hf⟩ := hx
  obtain ⟨g,hg⟩ := hy
  refine ⟨dist f g,?_⟩
  exact (Proof.defining (.distribute (k := k) f.wk g.wk (.var .here))).trans
    ((hf.fn (n := 0) (t := low k) _).trans (hg.arg (n := 0) (t := low k) x))

end SmallSearch

theorem Numeric.bracket {x : Term (N::Γ) (low k)} (h : Numeric x) :
    SmallSearch.Abstracts x := by
  induction h with
  | var v => exact SmallSearch.abstract_var v
  | num n => exact SmallSearch.abstract_const (.num n)
  | @prim k f h => exact SmallSearch.abstract_const (.prim k f h)
  | app _ _ ih jh => exact ih.app jh

end Idempotent_Ultrafilters.Higher.Fc
