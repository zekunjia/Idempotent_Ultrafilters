module

public import Idempotent_Ultrafilters.SatForm

/-! # Iterating a formula compiler on the predicate variable -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Internal.SatLang

open Encodable Denumerable

def expand (f : ℕ → ℕ) (seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | n+1 => f (expand f seed n)

theorem expand_pr {f : ℕ → ℕ} (h : Primrec f) (seed : ℕ) : Primrec (expand f seed) := by
  refine (Primrec.nat_rec₁ (f := fun _ x => f x) seed (h.comp Primrec.snd).to₂).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

end Idempotent_Ultrafilters.Higher.Internal.SatLang
