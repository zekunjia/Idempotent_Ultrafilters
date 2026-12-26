module

public import Idempotent_Ultrafilters.GalvinDomain
public import Idempotent_Ultrafilters.RamseyReadout

/-! # Internal terms and predicates for finite patterns -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Galvin

open ForcingName Set

variable {M : Set V}

def rest (Y s : Set ℕ) := {j ∈ Y | ∀ i ∈ s, i < j}

theorem rest_term (h : TransitiveZF M) {k : ℕ} {Y s : Env k → Set ℕ}
    (a : RealTerm M Y) (b : RealTerm M s) : RealTerm M (fun v => rest (Y v) (s v)) := by
  apply realAbstraction h (fun v j => j ∈ Y v ∧ ∀ i ∈ s v, i < j)
  have j := (first M k).num h
  apply (FilterTest.digit j a.weaken).and
  apply allNat h
  have i := (first M (k+1)).num h
  exact (FilterTest.digit i b.weaken.weaken).imp ((i.mem j.lift).congr fun _ _ => nat_mem)

theorem insert_term (h : TransitiveZF M) {k : ℕ} {j : Env k → ℕ} {s : Env k → Set ℕ}
    (a : Number M j) (b : RealTerm M s) : RealTerm M (fun v => insert (j v) (s v)) := by
  have i := (first M k).num h
  exact realAbstraction h (fun v n => n = j v ∨ n ∈ s v)
    (((i.eq a.lift).congr fun _ _ => nat_inj.eq_iff).or (FilterTest.digit i b.weaken))

theorem accept_def (h : TransitiveZF M) {F : Mixed.Family} (hf : family F ∈ M)
    {k : ℕ} {s B : Env k → Set ℕ} (a : RealTerm M s) (b : RealTerm M B) :
    Definable M (fun v => Accept M F (s v) (B v)) := by
  unfold Accept
  apply FilterTest.forallReal h
  have E := (first M k).toReal h
  apply (subsetReal h E b.weaken).imp
  apply (infinite_def h E).imp
  apply exNat h
  have n := (first M (k+1)).num h
  have j := (first M (k+2)).num h
  have seg : RealTerm M (fun v : Env (k+2) => asReal (v 1) ∩ Iio (num (v 0))) :=
    realAbstraction h (fun v i => i ∈ asReal (v 1) ∧ i < num (v 0))
      ((FilterTest.digit j E.weaken.weaken).and ((j.mem n.lift).congr fun _ _ => nat_mem))
  exact ((Ramp.join h a.weaken.weaken seg).mem (Term.param hf)).congr fun _ _ => mem_family

theorem reject_def (h : TransitiveZF M) {F : Mixed.Family} (hf : family F ∈ M)
    {k : ℕ} {s B : Env k → Set ℕ} (a : RealTerm M s) (b : RealTerm M B) :
    Definable M (fun v => Reject M F (s v) (B v)) := by
  unfold Reject
  apply FilterTest.forallReal h
  have E := (first M k).toReal h
  exact (subsetReal h E b.weaken).imp
    ((infinite_def h E).imp (accept_def h hf a.weaken E).neg)

end Idempotent_Ultrafilters.Universe.Galvin
