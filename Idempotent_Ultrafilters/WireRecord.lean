module

public import Idempotent_Ultrafilters.WireMachine

/-! # Definability and correctness of finite transition records -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Wire

variable {P : Type} [Preorder P] {X : V} {S : Site M P}

namespace Machine

variable (L : Machine S X) (p : P)

theorem atIndex_def (h : TransitiveZF M) (hx : X ∈ M) {k : ℕ}
    {b x : Env k → V} {i : Env k → ℕ} (hb : Term M b) (hi : Number M i) (ha : Term M x) :
    Definable M (fun v => atIndex X (b v) (i v) (x v)) :=
  hb.relation ((Term.param hx).pair hi h) ha h

theorem record_def (h : TransitiveZF M) (hx : X ∈ M) {k : ℕ}
    {b c r t : Env k → V} {n : Env k → ℕ} (hb : Term M b) (hc : Term M c)
    (hn : Number M n) (hr : Term M r) (ht : Term M t) :
    Definable M (fun v => L.Record p (b v) (c v) (n v) (r v) (t v)) := by
  unfold Record
  apply (ht.relation (Term.param (nat_mem_model h 0)) (Term.param (S.internal h p)) h).and
  apply allNat h
  apply Tower.ball h (Term.param S.inside)
  have i := ((first M k).num h).lift
  have u := first M (k+1)
  apply (ht.weaken.weaken.relation i u h).imp
  apply Definable.and
  · exact ((i.eq hn.lift.lift).congr fun _ _ => nat_inj.eq_iff).imp (u.eq hr.weaken.weaken)
  apply Definable.imp
  · exact (i.mem hn.lift.lift).congr fun _ _ => nat_mem
  apply Tower.bex h (Term.param hx)
  have x := first M (k+2)
  apply (atIndex_def h hx hb.weaken.weaken.weaken i.lift x).and
  apply Tower.bex h (Term.param hx)
  have y := first M (k+3)
  apply (atIndex_def h hx hc.weaken.weaken.weaken.weaken i.lift.lift y).and
  apply Tower.bex h (Term.param S.inside)
  have d := first M (k+4)
  exact (L.definable u.weaken.weaken.weaken x.weaken.weaken y.weaken d).and
    (ht.weaken.weaken.weaken.weaken.weaken.relation (Number.succ i.lift.lift.lift h) d h)

theorem runs_def (h : TransitiveZF M) (hx : X ∈ M) {k : ℕ}
    {b c r : Env k → V} {n : Env k → ℕ} (hb : Term M b) (hc : Term M c)
    (hn : Number M n) (hr : Term M r) :
    Definable M (fun v => L.Runs p (b v) (c v) (n v) (r v)) := by
  apply (L.record_def p h hx hb.weaken hc.weaken hn.lift hr.weaken (first M k)).ex.congr
  intro v _
  simp only [drop_cons,Fin.cons_zero,Runs]

end Machine

end Wire

end Idempotent_Ultrafilters.Universe
