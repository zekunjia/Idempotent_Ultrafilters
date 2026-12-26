module

public import Idempotent_Ultrafilters.SecondEquivalence

/-! # Standard validity for arbitrary families of sets of numbers -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second

open Lambda.Henkin

namespace System

def onNaturals (D : Set (Set ℕ)) : System where
  Num := ℕ
  sets := D
  zero := 0
  succ := Nat.succ
  un := fun {f} _ => f
  bin := fun {f} _ => f

theorem nat_calc (D : Set (Set ℕ)) (x : ℕ → ℕ) (p : Lambda.Pure) :
    (onNaturals D).carrier.calc x p = p.val x := by
  induction p <;> simp only [Carrier.calc,Lambda.Pure.val, *] <;> rfl

theorem nat_valid (D : Set (Set ℕ)) (p : FiniteTest) :
    FiniteTest.Valid (onNaturals D).carrier p ↔ FiniteTest.Standard p := by
  have e (x : ℕ → ℕ) :
      (onNaturals D).carrier.calc x = (fun q => q.val x) :=
    funext (nat_calc D x)
  unfold FiniteTest.Valid FiniteTest.Standard FiniteTest.holds
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun c =>
    forall_congr' fun d => ?_
  exact (Iff.of_eq (congrArg (fun f : Lambda.Pure → ℕ => FiniteTest.withValues f p)
    (e (FiniteTest.args 0 a b c d)))).trans (FiniteTest.withValues_val _ _)

theorem full_base : (onNaturals Set.univ).Base where
  nonzero := Nat.succ_ne_zero
  induction _ b s i := Nat.rec b s i
  delta _ _ _ := Set.mem_univ _

theorem test_count : tests.length = 61 := by
  rfl

theorem nat_truth_iff_oj (D : Set (Set ℕ)) (h : (onNaturals D).Base) :
    (onNaturals D).Truth ↔ (onNaturals D).OJ :=
  truth_iff_oj h fun p m => (nat_valid D p).mpr (standard_tests p m)

end System

end Idempotent_Ultrafilters.Higher.Second
