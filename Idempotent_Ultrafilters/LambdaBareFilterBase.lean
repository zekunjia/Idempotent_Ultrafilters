module

public import Idempotent_Ultrafilters.LambdaCoreSignal
public import Idempotent_Ultrafilters.LambdaRecursiveExpand

/-! # Unindexed formulation of freeness -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace CoreSearch

open Search Term

variable {H : List (Form Γ)} {u : Var Γ F} {v : Var Γ R}

open Arith

theorem add_interp (i j : Term Γ N) (γ : ctx Γ) :
    (add i j).interp γ = Nat.add (i.interp γ) (j.interp γ) := by
  rw [add,interp_recursor]
  generalize j.interp γ = n
  change ℕ at n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem flip_interp (x : Term Γ N) (γ : ctx Γ) :
    (flip x).interp γ = Nat.sub 1 (x.interp γ) := by
  rw [flip,interp_recursor]
  generalize x.interp γ = n
  change ℕ at n
  cases n with
  | zero => rfl
  | succ n => exact (Nat.sub_eq_zero_of_le (Nat.succ_le_succ (Nat.zero_le n))).symm

theorem opposite_interp (x : Term Γ R) (γ : ctx Γ) :
    (opposite x).interp γ = (bar x).interp γ := by
  apply Ty.ext
  intro n
  exact flip_interp (x.wk.app (.var .zero)) (γ,n)

theorem requirements_iff (u : F.den) :
    (requirements (Γ := [F]) .zero).holds ((),u) ↔
      (clauses (Γ := [F]) .zero).holds ((),u) := by
  rw [clauses_iff]
  refine and_congr (forall_congr' fun f : R.den => ?_) ?_
  · let x : Term [R,F] R := .var .zero
    let U : Term [R,F] F := .var (.succ .zero)
    apply (Form.holds_or (mem U x) (mem U (opposite x)) (((),u),f)).trans
    change (u f = 0 ∨ u ((opposite x).interp (((),u),f)) = 0) ↔ _
    rw [opposite_interp x (((),u),f),bar_interp x (((),u),f)]
    exact Iff.rfl
  have e (f : R.den) (n m : ℕ) :
      (add (.succ (.var (.succ .zero))) (.var .zero) :
        Term [N,N,R,F] N).interp (((((),u),f),n),m) = n + 1 + m :=
    add_interp _ _ _
  constructor
  · intro g f hf n
    obtain ⟨m,hm⟩ := g f hf n
    change ℕ at m
    refine ⟨n + 1 + m,by omega,?_⟩
    exact (congrArg (fun j : ℕ => f j) (e f n m)).symm.trans hm
  · intro g f hf n
    obtain ⟨i,hi,w⟩ := g f hf n
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    exact ⟨j,(congrArg (fun k : ℕ => f k) (e f n j)).trans w⟩

theorem requirements_unindexed (u : Var Γ F) : (requirements u).Unindexed := by
  simp only [requirements,Form.or,Form.neg,later,mem,isZero,opposite,flip,stop,add,inc,
    one,Term.wk,Term.rename,Form.Unindexed,Term.Unindexed,true_and]

end CoreSearch

end Idempotent_Ultrafilters.Higher.Lambda
