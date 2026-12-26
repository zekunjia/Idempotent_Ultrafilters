module

public import Idempotent_Ultrafilters.ProgramSelection
public import Idempotent_Ultrafilters.ProgramArithmeticStandard
public import Idempotent_Ultrafilters.NumericalTableList

/-! # Compatibility of explicit symbol assignments with numerical carriers -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


open Lambda.Henkin

structure Vocabulary where
  unary : List (PRCode 1)
  binary : List (PRCode 2)
  first : (unary.map standard.unary).Nodup
  second : (binary.map standard.binary).Nodup

namespace Vocabulary

variable (V : Vocabulary)

noncomputable def oneCode {f : ℕ → ℕ} (p : Primrec f) : PRCode 1 :=
  select standard.unary V.unary f (one_symbol p)

noncomputable def twoCode {f : ℕ → ℕ → ℕ} (p : Primrec₂ f) : PRCode 2 :=
  select standard.binary V.binary f (two_symbol p)

theorem std_unary {f : ℕ → ℕ} (p : Primrec f) : standard.unary (V.oneCode p) = f :=
  correct _ _ _ _

theorem std_binary {f : ℕ → ℕ → ℕ} (p : Primrec₂ f) : standard.binary (V.twoCode p) = f :=
  correct _ _ _ _

structure Implements (C : Carrier) (M : Model C.Num) : Prop where
  zero : C.zero = M.zero
  succ : C.succ = M.succ
  unary : ∀ {f : ℕ → ℕ} (p : Primrec f), C.unary p = M.unary (V.oneCode p)
  binary : ∀ {f : ℕ → ℕ → ℕ} (p : Primrec₂ f), C.binary p = M.binary (V.twoCode p)

variable {V} {C : Carrier} {M : Model C.Num} (h : V.Implements C M)

include h in
theorem Implements.use1 {f : ℕ → ℕ} (p : Primrec f) {x : PRCode 1}
    (m : x ∈ V.unary) (e : standard.unary x = f) : C.unary p = M.unary x :=
  (h.unary p).trans (congrArg M.unary (prescribed V.first m e _))

include h in
theorem Implements.use2 {f : ℕ → ℕ → ℕ} (p : Primrec₂ f) {x : PRCode 2}
    (m : x ∈ V.binary) (e : standard.binary x = f) : C.binary p = M.binary x :=
  (h.binary p).trans (congrArg M.binary (prescribed V.second m e _))

def core1 : List (PRCode 1) := [succ,pred,bar,sign,left,right]
def core2 : List (PRCode 2) := [add,mul,sub,min,max,pair,pick]

structure Core (V : Vocabulary) : Prop where
  one : core1 ⊆ V.unary
  two : core2 ⊆ V.binary

end Vocabulary

end Idempotent_Ultrafilters.Higher.PRCode
