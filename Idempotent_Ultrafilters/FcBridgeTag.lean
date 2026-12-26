module

public import Idempotent_Ultrafilters.FcDegree
public import Idempotent_Ultrafilters.FcProgramNames
public import Idempotent_Ultrafilters.ProgramVectorStandard
public import Idempotent_Ultrafilters.ProgramCourseNumerals
public import Idempotent_Ultrafilters.ProgramArithmeticStandard
public import Idempotent_Ultrafilters.LambdaCoreFree
public import Idempotent_Ultrafilters.LambdaCoreBooleans

/-! # Closed recursion terms for the tagged numerical program library -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.IntoLambda

open Degree
open scoped Lambda

noncomputable section

def tuple : (k : ℕ) → List.Vector ℕ (k+1) → Args k
  | 0, v => v.head
  | k+1, v => (v.head, tuple k v.tail)

theorem tuple_pr (k : ℕ) : Primrec (tuple k) := by
  induction k with
  | zero => exact Primrec.vector_head
  | succ _ ih => exact Primrec.vector_head.pair (ih.comp Primrec.vector_tail)

theorem arity_eq (k : ℕ) : Lambda.RecOnly.arity k = numeric k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (Lambda.N ⇒ₜ Lambda.RecOnly.arity k) = (Lambda.N ⇒ₜ numeric k)
    rw [ih]

def feed (k : ℕ) (t : Lambda.Term [] (numeric k)) :=
  Lambda.RecOnly.feed k
    ((cast (congrArg (Lambda.Term []) (arity_eq k).symm) t).interp ())

private theorem cast_free {σ τ : Lambda.Ty} (d : σ = τ) (s : Lambda.Term [] σ)
    (hs : s.Unindexed) : (cast (congrArg (Lambda.Term []) d) s).Unindexed := by
  cases d
  exact hs

theorem program (k : ℕ) (f : Args k → ℕ) (h : Primrec f) :
    ∃ t : Lambda.Term [] (numeric (k+1)), t.Unindexed ∧
      ∀ v, feed (k+1) t v = f (tuple k v) := by
  obtain ⟨t,a,e⟩ := Lambda.RecOnly.represent (h.comp (tuple_pr k))
  refine ⟨_,cast_free (arity_eq _) t a.unindexed,fun v => ?_⟩
  unfold feed
  rw [cast_cast]
  exact e v


open PRCode List.Vector

variable {n : ℕ}

def compiled (p : PRCode n) : Lambda.Term [] (numeric n) :=
  cast (congrArg (Lambda.Term []) (arity_eq n)) p.compile

theorem compiled_free (p : PRCode n) : (compiled p).Unindexed := by
  exact cast_free (arity_eq n) _ p.compile_unindexed

theorem compiled_feed (p : PRCode n) (x : Fin n → ℕ) :
    feed n (compiled p) (ofFn x) = standard.run p x := by
  unfold feed compiled
  rw [cast_cast]
  exact p.compile_interp x

def tagged (p : PRCode n) : PRCode (n+3) :=
  PRCode.choose.at3 (.get 0) (.comp p fun i => .get i.castSucc.succ.succ)
    (PRCode.num (Programs.tag p))

theorem run_tagged {A : Type} (M : Model A) (p : PRCode n) (x : Fin (n+3) → A) :
    M.run (tagged p) x =
      M.branch (x 0) (M.run p (fun i => x i.castSucc.succ.succ)) (M.num (Programs.tag p)) := by
  simp only [tagged,M.run_at3,M.run_get,M.run_comp,M.run_num]
  rfl

theorem take_ofFn (x : Fin (n+1) → ℕ) :
    Programs.take n (tuple n (ofFn x)) = fun i => x i.castSucc := by
  induction n with
  | zero => exact funext fun i => nomatch i
  | succ n ih =>
    simp only [tuple,Programs.take,head_ofFn,tail_ofFn,ih]
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp only [Fin.cons_succ]; rfl

theorem tagged_eval (p : PRCode n) (v : List.Vector ℕ (n+3)) :
    feed (n+3) (compiled (tagged p)) v = Programs.symbol p (tuple (n+2) v) := by
  rw [← ofFn_get v,compiled_feed,run_tagged, std_branch, std_num]
  simp only [Programs.symbol,tuple,head_ofFn,tail_ofFn,take_ofFn]

end

end Idempotent_Ultrafilters.Higher.Fc.IntoLambda
