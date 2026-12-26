module

public import Idempotent_Ultrafilters.SampleMenuSearch

/-! # Internal coding of the finite menu search -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.MenuTable

open ForcingName Track Menu

variable {M : Set V} {T : MenuTable} {A : V}

theorem key_term (h : TransitiveZF M) {l : ℕ} {r : Env l → V}
    {a i : Env l → ℕ} (hr : Term M r) (ha : Number M a) (hi : Number M i) (b : ℕ) :
    Term M fun v => key (readAt (r v)) (entry (a v)) b (i v) :=
  (hr.readAt hi h).pair (slot_term h ha hi b) h

theorem check_coded (h : TransitiveZF M) (ht : T.Internal M) (ha : A ∈ M) :
    Track.Query.Coded M (T.Check A) := by
  intro l a X r ca hx hr
  have n := size_def h ca
  unfold Check
  apply allNat h
  have i := (first M l).num h
  have ki (b : ℕ) := key_term h hr.weaken ca.lift i b
  have m := slot_term h ca.lift i 2
  apply ((i.mem n.lift).congr fun _ _ => nat_mem).imp
  apply Definable.and
  · apply allNat h
    have j := (first M (l+1)).num h
    have kj (b : ℕ) := key_term h hr.weaken.weaken ca.lift.lift j b
    have co (b : ℕ) := ((ki b).weaken.pair (kj b) h).mem (Term.param ht.compat)
    exact ((j.mem n.lift.lift).congr fun _ _ => nat_mem).imp ((co 0).and (co 1))
  have mask (b : ℕ) := (ki b).mem (Term.param ht.mask)
  apply (((hr.weaken.readAt i h).mem (Term.param ha)).iff ((mask 0).iff (mask 1)).neg).and
  apply (Diagonal.le i m).and
  apply (((m.mem n.lift).congr fun _ _ => nat_mem).imp (FilterTest.digit m hx.weaken)).and
  apply allNat h
  have j := (first M (l+1)).num h
  have c := numbered h j m.lift
  have row (b : ℕ) := (key_term h hr.weaken.weaken ca.lift.lift c b).mem (Term.param ht.row)
  exact ((j.mem i.lift).congr fun _ _ => nat_mem).imp
    (((c.mem n.lift.lift).congr fun _ _ => nat_mem).imp ((row 0).and (row 1)))

end Idempotent_Ultrafilters.Universe.Sample.MenuTable
