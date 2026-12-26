module

public import Idempotent_Ultrafilters.LambdaExLaw
public import Idempotent_Ultrafilters.LambdaCodeLaws

/-! # A term for every numerical formula, with a derivation of correctness -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

open Arith

open Search Compile

variable {Γ : Ctx} {H : List (Form Γ)} {m : Var Γ F}

theorem searches_up (hm : searches m ∈ H) (t : Ty) :
    searches (m.succ (τ := t)) ∈ up H t := List.mem_map.mpr ⟨_,hm,rfl⟩

theorem Compile.allLaw (hm : searches m ∈ H) (a : Term (N :: Γ) N) {p : Form (N::Γ)}
    (h : Proves (up H N) ((Form.eq a .zero).iff p)) :
    Proves H ((Form.eq (allCode (.var m) a) .zero).iff (.all N p)) := by
  have hn := (notLaw (H := up H N) a).chain h.negIff
  have he := (exLaw hm (notCode a)).chain (Proof.exIff hn)
  exact (notLaw _).chain (he.negIff.chain Proof.notEx)

theorem evalWith_correct (hm : searches m ∈ H) (p : Form Γ) (hp : Numerical p) :
    Proves H ((Form.eq (evalWith (.var m) p) .zero).iff p) := by
  induction hp with
  | eq x y => exact eqLaw x y
  | bot => exact .conj (.nonzero .zero) (.intro (explode first))
  | imp _ _ ih jh => exact (impLaw _ _).chain ((ih hm).impIff (jh hm))
  | and _ _ ih jh => exact (andLaw _ _).chain ((ih hm).andIff (jh hm))
  | all _ ih => exact allLaw hm _ (ih (searches_up hm N))
  | ex _ ih => exact (exLaw hm _).chain (Proof.exIff (ih (searches_up hm N)))

theorem realWith_correct (hm : searches m ∈ H) (p : Form (N::Γ)) (hp : Numerical p) :
    Proves H (.all N ((Form.eq ((realWith (.var m) p).wk.app (.var .zero)) .zero).iff p)) :=
  .gen ((zeroIff (evalWith (.var (.succ m)) p).newest).chain
    (evalWith_correct (searches_up hm N) p hp))

end Idempotent_Ultrafilters.Higher.Lambda
