module

public import Idempotent_Ultrafilters.LambdaDefFn
public import Idempotent_Ultrafilters.ProgramIdentities

/-! # Numerical programs in an unindexed frame

The numerical operations are interpretations of programs with their defining
equations. No identities of extensionally equal programs are required.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

structure Weak (C : Frame false) where
  V : PRCode.Vocabulary
  M : PRCode.Model C.Num
  implements : V.Implements C.toCarrier M
  core : V.Core
  arith : M.Arithmetic
  captured : ∀ {f : C.Num → C.Num}, M.Computed f → C.toCarrier.Realizes f
  projects : C.Projects

namespace Weak

class Graphs (C : Frame false) : Prop where
  successor : C.DefFn C.succ
  unary : ∀ {f : ℕ → ℕ} (p : Primrec f), C.DefFn (C.unary p)
  paired : ∀ {g : ℕ → ℕ → ℕ} (p : Primrec₂ g),
    C.DefFn (fun z => C.binary p (C.left z) (C.right z))

theorem primrec (C : Frame false) [Graphs C] {f : ℕ → ℕ} (r : Primrec f) :
    C.DefFn (C.unary r) := Graphs.unary r

theorem succ (C : Frame false) [Graphs C] : C.DefFn C.succ := Graphs.successor

theorem binary {C : Frame false} [Graphs C] {f h : C.Num → C.Num}
    (a : C.DefFn f) (b : C.DefFn h) {g : ℕ → ℕ → ℕ} (r : Primrec₂ g) :
    C.DefFn fun z => C.binary r (f z) (h z) := by
  simpa only [left_pair,right_pair] using (Graphs.paired r).comp (a.pair b)

end Weak
end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
