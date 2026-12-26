module

public import Idempotent_Ultrafilters.ProgramIndexStd

/-! # Guarded specialization at a designated machine address -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


/-- The special branch is entered only after re-encoding the recovered
parameter and comparing the whole address. The second input of that
branch is the original, unmodified machine input. -/
def route (c : ℕ) (special : PRCode 2) (other : PRCode 1) : PRCode 1 :=
  let n := left.at1 (.get 0 : PRCode 1)
  let a := right.at1 (indexData.at1 n)
  ifEq n (indexNat.at2 (num c) a) (special.at2 a (.get 0)) other

namespace Model.Arithmetic

variable {A : Type} {M : Model A} (h : M.Arithmetic)
open scoped Classical
include h

theorem routed (c : ℕ) (s : PRCode 2) (d : PRCode 1) (n u : A) :
    M.unary (route c s d) (M.pair n u) =
      if n = M.indexNat (M.num c) (M.right (M.indexData n)) then
        M.binary s (M.right (M.indexData n)) (M.pair n u) else M.unary d (M.pair n u) := by
  unfold unary route
  simp only [h.run_ifEq,M.run_at1,M.run_at2,M.run_get,M.run_num]
  change (if M.left (M.pair n u) = M.indexNat (M.num c)
      (M.right (M.indexData (M.left (M.pair n u)))) then
    M.binary s (M.right (M.indexData (M.left (M.pair n u)))) (M.pair n u)
    else M.unary d (M.pair n u)) = _
  rw [h.left_pair]
  rfl

theorem route_hit (c : ℕ) (s : PRCode 2) (d : PRCode 1) (a u : A) :
    M.unary (route c s d) (M.pair (M.indexNat (M.num c) a) u) =
      M.binary s a (M.pair (M.indexNat (M.num c) a) u) := by
  rw [h.routed,h.indexData_spec,h.right_pair,ite_eq_left rfl]

theorem route_miss {b c : ℕ} (ne : b ≠ c) (s : PRCode 2) (d : PRCode 1) (a u : A) :
    M.unary (route c s d) (M.pair (M.indexNat (M.num b) a) u) =
      M.unary d (M.pair (M.indexNat (M.num b) a) u) := by
  rw [h.routed,ite_eq_right]
  intro e
  have t := congrArg (fun x => M.left (M.indexData x)) e
  simp only [h.indexData_spec,h.left_pair] at t
  exact ne (h.num_injective t)

end Model.Arithmetic

open Lambda.Henkin

theorem std_route {f : ℕ → ℕ} {c : ℕ} {s : PRCode 2} {d : PRCode 1}
    (old : standard.unary d = f)
    (ok : ∀ a u, standard.binary s a (Nat.pair (Frame.indexNat c a) u) =
      f (Nat.pair (Frame.indexNat c a) u)) :
    standard.unary (route c s d) = f := by
  funext z
  obtain ⟨n,u,rfl⟩ : ∃ n u, z = standard.pair n u :=
    ⟨_,_,(standard_arithmetic.pair_left_right z).symm⟩
  rw [standard_arithmetic.routed,std_num,std_indexNat,std_pair]
  split
  · rename_i e
    exact (congrArg (fun y => standard.binary s (standard.right (standard.indexData n))
      (Nat.pair y u)) e).trans ((ok _ _).trans (congrArg (fun y => f (Nat.pair y u)) e.symm))
  · rw [old]

end Idempotent_Ultrafilters.Higher.PRCode
