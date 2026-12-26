module

public import Idempotent_Ultrafilters.ProgramDomainTests
public import Idempotent_Ultrafilters.NumericalMixed

/-! # Reindexing the two columns of a joint set -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


open Lambda Lambda.Henkin

def mix := pair.at2 parity half

namespace Model

variable {A : Type} (M : Model A)

def mix := M.unary PRCode.mix

theorem mix_eq (i : A) : M.mix i = M.pair (M.parity i) (M.half i) := by
  unfold mix unary PRCode.mix
  rw [M.run_at2]; rfl

theorem Arithmetic.mix_odd {M : Model A} (h : M.Arithmetic) (x : A) :
    M.mix (M.succ (M.plus x x)) = M.pair M.one x := by
  obtain ⟨u,v⟩ := h.double x
  rw [M.mix_eq,M.half_succ,M.parity_succ,u,v,M.bar_zero,M.plus_zero]

end Model

theorem std_mix (i : ℕ) : standard.mix i = Nat.pair (i % 2) (i / 2) := by
  have d := standard_arithmetic.halve i
  have p := standard_arithmetic.parity_bound i
  rw [std_plus,std_plus] at d
  rw [std_le,std_one] at p
  rw [standard.mix_eq,std_pair]
  exact congrArg₂ Nat.pair (by omega) (by omega)

namespace Vocabulary

structure QueryOps (V : Vocabulary) : Prop extends V.DomainOps where
  joint : PRCode.mix ∈ V.unary

theorem Implements.odd_test {V : Vocabulary} {C : Carrier} {M : Model C.Num}
    (h : V.Implements C M) (k : V.QueryOps) (a : M.Arithmetic) :
    FiniteTest.Valid C Frame.oddTest := by
  have e : C.unary Frame.mixPr = M.mix := h.use1 _ k.joint (funext std_mix)
  intro x y z w
  simp only [Frame.oddTest,FiniteTest.holds,FiniteTest.withValues,Pure.pair,Carrier.calc,
    FiniteTest.args,h.zero,h.succ,h.as_pair k.toCore,h.as_add k.toCore,e]
  exact a.mix_odd x

end Vocabulary

end Idempotent_Ultrafilters.Higher.PRCode
