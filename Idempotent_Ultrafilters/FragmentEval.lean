module

public import Idempotent_Ultrafilters.FragmentSyntax
public import Idempotent_Ultrafilters.FragmentRules

/-! # Sound and total evaluation in sufficiently closed transitive sets -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fragment

open ForcingName Set Filter

variable {M N : Set V}

open Bounded

theorem numbers_mem : ∀ᶠ M in fragments, ∀ n, nat n ∈ M := by
  have e : Expr (fun _ : Env 0 => ZFSet.omega) := Expr.omega
  filter_upwards [e.closed,down] with M m t n
  exact t (m Fin.elim0 (fun i => Fin.elim0 i)) (nat_mem_omega n)

theorem evaluates : ∀ᶠ M in fragments, Evaluates M := by
  have u : Test fun M (v : Env 3) => ∃ t ∈ M, Stack (v 0) t ∧ Push M (v 0) (v 1) (v 2) t := by
    apply exValue
    exact (stack (Expr.var 1) (top 3)).and
      (push (Expr.var 1) (Expr.var 2) (Expr.var 3) (top 3))
  have e := u.transfer fun _ h _ hv => has_push h (hv 0) (hv 1) (hv 2)
  filter_upwards [e,numbers_mem,codes_mem,down] with M f numIn syntaxIn d
  refine ⟨numIn,fun φ => syntaxIn _ φ,?_⟩
  intro W s x hw hs hx
  exact f ![W,s,x] (Definable.cons_mem hw
    (Definable.cons_mem hs (Definable.cons_mem (d hw hx) (fun i => Fin.elim0 i))))

theorem certificates : ∀ᶠ M in fragments, ∀ W ∈ M, ∀ n, ∀ φ : Formula n, Certified M W (code φ) := by
  have u : Test fun M (v : Env 2) => ∀ n, (∃ φ : Formula n, code φ = v 1) →
      Certified M (v 0) (v 1) := by
    apply allNat
    exact (wellFormed (top 2).num (Expr.var 2)).imp (certified (Expr.var 1) (Expr.var 2))
  have e := u.transfer (by
    rintro _ h v hv _ ⟨φ,e⟩
    rw [← e]
    exact code_certified h (hv 0) φ)
  filter_upwards [e,codes_mem] with M a m W hw n φ
  exact a ![W,code φ] (Definable.cons_mem hw
    (Definable.cons_mem (m n φ) (fun i => Fin.elim0 i))) n ⟨φ,rfl⟩

def Complete (M : Set V) : Prop :=
  Down M ∧ Evaluates M ∧ ∀ W ∈ M, ∀ n, ∀ φ : Formula n, Certified M W (code φ)

theorem complete : ∀ᶠ M in fragments, Complete M :=
  down.and (evaluates.and certificates)

theorem Complete.zf (h : TransitiveZF M) : Complete M := at_zf complete h

end Idempotent_Ultrafilters.Universe.Fragment
