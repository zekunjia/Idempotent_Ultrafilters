module

public import Idempotent_Ultrafilters.SecondBridgeTranslations

/-! # Both tower transitions are arithmetic in just the preceding column -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Bridge

open Lambda Lambda.Henkin Internal.Jump.Verification
open PRCode (Model)

noncomputable def atZero : PRCode 1 := toDiag.at2 (.get 0) .zero
noncomputable def atPair : PRCode 1 := toDiag.at2 PRCode.right PRCode.left

variable {S : System} {M : Model S.Num} (s : S.Base) (b : Tables.Base S.carrier)
  (h : Sound S M)

theorem zero_route (e : S.Num) :
    M.unary atZero e = M.binary toDiag e M.zero := by
  rw [atZero,Model.unary,M.run_at2,M.run_get,M.run_zero]
  rfl

theorem pair_route (z : S.Num) :
    M.unary atPair z = M.binary toDiag (M.right z) (M.left z) := by
  rw [atPair,Model.unary,M.run_at2]
  rfl

include h in
theorem Sound.num (n : ℕ) : S.num n = M.num n := by
  induction n with
  | zero => exact h.zero
  | succ k ih => rw [System.num,M.num_succ,h.succ,ih]

include s h in
theorem Sound.present (p : PRCode 1) : S.graph (M.unary p) ∈ S.sets := by
  let t := single p (.un (Primrec.fst.comp Primrec.unpair) (.var 1))
  have ht : S.Expr (fun i j => t.eval S [j,i]) := S.term_expr [] t
  have e (i j) : t.eval S [j,i] = M.unary p (S.left i) := h.single_eval [j,i] _ _
  simp only [e] at ht
  exact s.qf (.eq ht System.Expr.first.right)

def transition (S : System) (M : Model S.Num) (f : PRCode 1) (Y : Set S.Num) (z : S.Num) :=
  S.oracle Y step (M.unary f z)

def route (s : S.Base) (b : Tables.Base S.carrier) (M : Model S.Num) (f : PRCode 1) :
    (s.model b).Transition := fun Y z => (s.model b).jump Y step (M.unary f z)

include h in
theorem generate [(s.model b).SyntaxLaws] (g : (s.model b).SatAll) (f : PRCode 1) :
    (s.model b).Towers (route s b M f) := by
  let a : S.FunctionGraph := ⟨M.unary f,h.present s f⟩
  let p : Frame.Op (s.model b) :=
    .pre (M.unary f) (Frame.Poly.read (C := s.model b) a (Frame.Poly.last (σ := N)))
      (.ofJump (s.model b) step)
  apply (s.model b).generates g _ p
  exact fun Y z => Frame.Op.eval_ofJump _ _ _ _

end Idempotent_Ultrafilters.Higher.Second.Bridge
