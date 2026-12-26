module

public import Idempotent_Ultrafilters.PrimaryZFCode
public import Idempotent_Ultrafilters.UniverseTrackDiagonal

/-!
# An internal pairing exists without choice

The graph criterion for a bijection is equivalent to definability of its
inverse as a binary numerical operation. In particular the standard
pairing gives an instance in every transitive ZF domain.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.BinarySplit

open ForcingName

variable {M : Set V}

theorem pairing_iff (h : TransitiveZF M) (e : ℕ ≃ ℕ × ℕ) :
    Pairing M e ↔ Binary M (fun i j => e.symm (i,j)) := by
  refine ⟨fun he => he.inverse h,fun inv => ?_⟩
  apply omegaGraph_of_term h
  apply Term.of_graph (fun _ _ => ordered_mem h (nat_mem_model h _) (nat_mem_model h _))
  have d : Definable M fun v : Env 2 =>
      ∃ i j : ℕ, e.symm (i,j) = num (v 1) ∧ v 0 = ZFSet.pair (nat i) (nat j) := by
    apply exNat h
    apply exNat h
    have i := ((first M 2).num h).lift
    have j := (first M 3).num h
    have n := ((Term.var M (1 : Fin 2)).num h).lift.lift
    exact (((inv i j).eq n).congr fun _ _ => nat_inj.eq_iff).and
      ((first M 1).weaken.weaken.eq (i.pair j h))
  apply d.congr
  intro v _
  change _ ↔ v 0 = entry e (num (v 1))
  constructor
  · rintro ⟨i,j,t,s⟩
    rw [entry,← t,e.apply_symm_apply]
    exact s
  · intro t
    exact ⟨(e (num (v 1))).1,(e (num (v 1))).2,e.symm_apply_apply _,t⟩

theorem standard_pairing (h : TransitiveZF M) : Pairing M Nat.pairEquiv.symm := by
  rw [pairing_iff h]
  change Binary M Nat.pair
  intro k i j a b
  have lt : Definable M (fun v : Env (k+1) => i (drop v) < j (drop v)) :=
    (a.lift.mem b.lift).congr fun _ _ => by simp
  have x := plus h (times h b b) a
  have y := plus h (plus h (times h a a) a) b
  apply Term.of_graph (fun _ _ => nat_mem_model h _)
  apply ((lt.and ((first M k).eq x.lift)).or (lt.neg.and ((first M k).eq y.lift))).congr
  intro v _
  change _ ↔ v 0 = nat (Nat.pair (i (drop v)) (j (drop v)))
  by_cases d : i (drop v) < j (drop v) <;> simp [Nat.pair,d]

end Idempotent_Ultrafilters.Universe.BinarySplit
