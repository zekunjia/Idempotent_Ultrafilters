module

public import Idempotent_Ultrafilters.LambdaSubst

/-! # Pure numerical expressions and their typed instantiations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ : Ctx} {t : Ty}

inductive Pure where
  | var (i : ℕ)
  | zero
  | succ (p : Pure)
  | prim {f : ℕ → ℕ} (hf : Primrec f) (p : Pure)
  | bin {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) (p q : Pure)

def Pure.fill (s : ℕ → Term Γ N) : Pure → Term Γ N
  | .var i => s i
  | .zero => .zero
  | .succ p => .succ (p.fill s)
  | .prim hf p => .app (.prim hf) (p.fill s)
  | .bin hf p q => .app (.app (.bin hf) (p.fill s)) (q.fill s)

def Pure.val (x : ℕ → ℕ) : Pure → ℕ
  | .var i => x i
  | .zero => 0
  | .succ p => (p.val x).succ
  | @prim f _ p => f (p.val x)
  | @bin f _ p q => f (p.val x) (q.val x)

theorem Pure.eval (p : Pure) (s : ℕ → Term Γ N) (e : ctx Γ) :
    (p.fill s).interp e = p.val (fun i => (s i).interp e) := by
  induction p with
  | var i | zero => rfl
  | succ p ih => exact congrArg Nat.succ ih
  | @prim f _ p ih => exact congrArg f ih
  | @bin f _ p q ih jh => exact congr (congrArg f ih) jh

end Idempotent_Ultrafilters.Higher.Lambda
