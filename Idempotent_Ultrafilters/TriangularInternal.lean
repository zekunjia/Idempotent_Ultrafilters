module

public import Idempotent_Ultrafilters.TriangularPair
public import Idempotent_Ultrafilters.PrimaryZFPairing

/-! # The diagonal enumeration in every transitive ZF domain -/

@[expose] public section

namespace Idempotent_Ultrafilters.Triangular

open Universe ForcingName

theorem twice (n : ℕ) : start n + start n = n * (n+1) := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [step,show (n+1)*(n+1+1) = n*(n+1) + (n+1)*2 from by ring]
    omega

theorem internal {M : Set V} (h : TransitiveZF M) : BinarySplit.Pairing M coding.symm := by
  rw [BinarySplit.pairing_iff h]
  change Universe.Binary M pair
  intro k i j a b
  have g : Number M (fun v => start (i v + j v)) := by
    apply Term.of_graph (fun _ _ => nat_mem_model h _)
    have x := first M k
    have y := plus h a.lift b.lift
    have z := plus h (x.num h) (x.num h)
    apply ((x.mem (Term.param h.infinity)).and (z.eq (times h y (Number.succ y h)))).congr
    intro v _
    let n := i (drop v) + j (drop v)
    change v 0 ∈ ZFSet.omega ∧ nat (num (v 0) + num (v 0)) = nat (n * (n+1)) ↔
      v 0 = nat (start n)
    rw [nat_inj.eq_iff,← twice]
    constructor
    · rintro ⟨e,d⟩
      exact (nat_num e).symm.trans (congrArg nat (by omega))
    · intro e
      rw [e,num_nat]
      exact ⟨nat_mem_omega _,rfl⟩
  exact plus h g b

end Idempotent_Ultrafilters.Triangular
