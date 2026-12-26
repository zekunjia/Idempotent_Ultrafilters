module

public import Idempotent_Ultrafilters.ArrayRecordRead
public import Idempotent_Ultrafilters.UniverseZorn

/-! # First-order definitions of the occurrence tests on records -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {K : V}

open Words

namespace Arrays

variable {R : Words.Family} {G : Set (Reservoir M)} {A B D : Set ℕ}

variable {k : ℕ} {x : Env k → V} {i : Env k → ℕ} {a b : Env k → Set ℕ}

theorem mask_test (h : TransitiveZF M) (ha : RealTerm M a) (hb : RealTerm M b) :
    Definable M fun v => mask (a v) = mask (b v) := by
  apply Definable.congr _ (fun _ _ => mask_eq.symm)
  apply allNat h
  have n := (first M k).num h
  have z : Definable M (fun v : Env (k+1) => num (v 0) = 0) :=
    (n.eq (Term.param (nat_mem_model h 0))).congr fun _ _ => nat_inj.eq_iff
  exact z.neg.imp ((FilterTest.digit n ha.weaken).iff (FilterTest.digit n hb.weaken))

theorem listed_term (h : TransitiveZF M) (hx : Term M x) (hi : Number M i) :
    RealTerm M fun v => listed (x v) (i v) :=
  ((hx.readAt (i := fun _ => 1) (Term.param (nat_mem_model h 1)) h).readAt hi h).toReal h

theorem flag_test (h : TransitiveZF M) (hx : Term M x) (hi : Number M i) :
    Definable M fun v => flag (x v) (i v) :=
  hi.mem (hx.readAt (i := fun _ => 2) (Term.param (nat_mem_model h 2)) h)

theorem returns_term (h : TransitiveZF M) (hx : Term M x) (hi : Number M i) :
    RealTerm M fun v => returns (x v) (i v) := by
  unfold returns
  apply realAbstraction h
  apply exNat h
  have j := (first M (k+1)).num h
  exact (mask_test h (listed_term h hx.weaken.weaken j)
    (block_term h (listed_term h hx hi).weaken.weaken ((first M k).num h).lift)).and
    (flag_test h hx.weaken.weaken j)

theorem exhibits_test (h : TransitiveZF M) (hx : Term M x)
    (ha : RealTerm M a) (hb : RealTerm M b) :
    Definable M fun v => exhibits (x v) (a v) (b v) := by
  apply ((hx.readAt (i := fun _ => 0) (Term.param (nat_mem_model h 0)) h).eq hb).and
  apply exNat h
  have n := (first M k).num h
  exact (flag_test h hx.weaken n).and ((mask_test h ha.weaken (listed_term h hx.weaken n)).or
    (mask_test h ha.weaken (returns_term h hx.weaken n)))

theorem Internal.recorded (t : Internal M R) (h : TransitiveZF M) : Recorded M R := by
  obtain ⟨z,hz,e⟩ := t
  have a := ((Term.var M (1 : Fin 2)).toReal h)
  have y := (first M 1).toReal h
  unfold Recorded
  refine Definable.congr ?_ (fun _ _ => (occurs_iff e _ _).symm)
  apply Tower.bex h (Term.param hz)
  exact exhibits_test h (first M 2) a.weaken y.weaken

end Arrays

end Idempotent_Ultrafilters.Universe
