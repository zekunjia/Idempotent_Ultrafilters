module

public import Idempotent_Ultrafilters.UniformMove
public import Idempotent_Ultrafilters.UniformTests

/-! # Definability of least viable choices -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Board
variable {A B p U X H : V}

namespace Schedule
variable (L : Schedule M) {r s : V} {n : ℕ}

variable {k : ℕ} {x a b : Env k → V} {i : Env k → ℕ}

theorem subset_test (h : TransitiveZF M) (ha : Term M a) (hb : Term M b) :
    Definable M (fun v => a v ⊆ b v) :=
  Tower.sub h ha hb

theorem good_def (h : TransitiveZF M) (hx : Term M x) (ha : Term M a) :
    Definable M (fun v => L.Good (x v) (a v)) := by
  have j := first M k
  apply ((covers_def h L.hA L.hB (h.transitive L.hA L.hp) j).and
    ((reads_def h L.hU j hx.weaken).and (ha.weaken.mem j))).ex.congr
  intro v _
  simp only [drop_cons,Fin.cons_zero,Good]

theorem ok_def (h : TransitiveZF M) (hx : Term M x) (hi : Number M i)
    (ha : Term M a) (hb : Term M b) :
    Definable M (fun v => L.OK (x v) (i v) (a v) (b v)) := by
  have d := (Term.param L.hg).app hi h (fun _ _ => L.fg)
  apply (subset_test h ha hb).and
  apply (L.good_def h hx hb).and
  apply (d.mem (Term.param L.hB)).imp
  apply Tower.bex h d
  exact subset_test h (first M k) hb.weaken

theorem step_def (h : TransitiveZF M) (hx : Term M x) (hi : Number M i)
    (ha : Term M a) (hb : Term M b) :
    Definable M (fun v => L.Step (x v) (i v) (a v) (b v)) := by
  unfold Step
  apply exNat h
  have m := (first M k).num h
  have t := (Term.param L.hf).app m h (fun _ _ => L.ff)
  apply (t.eq hb.weaken).and
  apply (L.ok_def h hx.weaken hi.lift ha.weaken hb.weaken).and
  apply allNat h
  have j := (first M (k+1)).num h
  exact ((j.mem m.lift).congr fun _ _ => nat_mem).imp
    (L.ok_def h hx.weaken.weaken hi.lift.lift ha.weaken.weaken
      ((Term.param L.hf).app j h (fun _ _ => L.ff))).neg

end Schedule

end Board

end Idempotent_Ultrafilters.Universe
