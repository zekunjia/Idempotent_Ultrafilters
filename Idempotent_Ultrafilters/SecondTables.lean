module

public import Idempotent_Ultrafilters.SecondFrame
public import Idempotent_Ultrafilters.NumericalOmegaReverse

/-! # Set formulations of compositional truth and the diagonal jump -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second

open Lambda.Henkin

namespace System

open Internal

variable (S : System)

def num : ℕ → S.Num
  | 0 => S.zero
  | n+1 => S.succ (num n)

def value := S.bin SatLang.termVal_pr

def cell (p s : S.Num) := S.pair p (S.bin SatLang.clip_pr p s)

def put (s i m : S.Num) := S.bin Frame.writePr (S.pair s i) m

structure Table (B T : Set S.Num) : Prop where
  eqn : ∀ t u s, S.cell (S.pair (S.num 0) (S.pair t u)) s ∈ T ↔ S.value s t = S.value s u
  less : ∀ t u s, S.cell (S.pair (S.num 1) (S.pair t u)) s ∈ T ↔
    S.bin Primrec.nat_sub (S.value s u) (S.value s t) ≠ S.zero
  pred : ∀ k t s, k = S.num 2 ∨ S.bin Primrec.nat_sub (S.num 6) k = S.zero →
    (S.cell (S.pair k t) s ∈ T ↔ S.value s t ∈ B)
  neg : ∀ p s, S.cell (S.pair (S.num 3) p) s ∈ T ↔ S.cell p s ∉ T
  both : ∀ p q s, S.cell (S.pair (S.num 4) (S.pair p q)) s ∈ T ↔
    S.cell p s ∈ T ∧ S.cell q s ∈ T
  quant : ∀ i p s, S.cell (S.pair (S.num 5) (S.pair i p)) s ∈ T ↔
    ∃ m, S.cell p (S.put s i m) ∈ T

def Truth := ∀ B ∈ S.sets, ∃ T ∈ S.sets, S.Table B T

def oracle (B : Set S.Num) : Jump.Formula → S.Num → Prop
  | .zero, n => n = S.zero
  | .read, n => n ∈ B
  | .neg p, n => ¬ oracle B p n
  | .both p q, n => oracle B p n ∧ oracle B q n
  | .ex p, n => ∃ m, oracle B p (S.pair n m)
  | .pre _ hf p, n => oracle B p (S.un hf n)

def Tower (B T : Set S.Num) :=
  (∀ z, S.pair S.zero z ∈ T ↔ z ∈ B) ∧ ∀ r z, S.pair (S.succ r) z ∈ T ↔
    S.oracle {i | S.pair r i ∈ T} Jump.Verification.step z

def OJ := ∀ B ∈ S.sets, ∃ T ∈ S.sets, S.Tower B T

end System

end Idempotent_Ultrafilters.Higher.Second
