module

public import Idempotent_Ultrafilters.JumpFormula

/-! # A single arithmetic formula for diagonal oracle halting -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Internal.Jump

open Encodable Denumerable Nat.Partrec
open Truth (Rel Primitive)

namespace Formula

def iff' (p q : Formula) : Formula :=
  .both (.neg (.both p (.neg q))) (.neg (.both q (.neg p)))

theorem eval_iff' (p q : Formula) (B : Rel) (n : ℕ) :
    (p.iff' q).eval B n ↔ (p.eval B n ↔ q.eval B n) := by
  simp only [iff',eval]
  tauto

def test (f : Rel) [DecidablePred f] (h : PrimrecPred f) : Formula :=
  .pre (fun n => if f n then 0 else 1)
    (Primrec.ite h (Primrec.const 0) (Primrec.const 1)) .zero

theorem eval_test (f : Rel) [DecidablePred f] (h : PrimrecPred f) (B : Rel) (n : ℕ) :
    (test f h).eval B n ↔ f n := by
  by_cases hn : f n <;> simp [test,eval,hn]

end Formula

namespace Verification

def entry (z : ℕ) : ℕ × ℕ := (ofNat Trace z.unpair.1).getI z.unpair.2

theorem entry_primrec : Primrec entry :=
  Primrec.list_getI.comp ((Primrec.ofNat Trace).comp (Primrec.fst.comp Primrec.unpair))
    (Primrec.snd.comp Primrec.unpair)

def traceTest : Formula :=
  let inRange := Formula.test (fun z => z.unpair.2 < (ofNat Trace z.unpair.1).length)
    (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.unpair)
      (Primrec.list_length.comp ((Primrec.ofNat Trace).comp (Primrec.fst.comp Primrec.unpair))))
  let query := Formula.pre (fun z => (entry z).1) (Primrec.fst.comp entry_primrec) .read
  let yes := Formula.test (fun z => (entry z).2 = 1)
    (Primrec.eq.comp (Primrec.snd.comp entry_primrec) (Primrec.const 1))
  .neg (.ex (.both inRange (.neg (query.iff' yes))))

theorem traceTest_eval (B : Rel) (n : ℕ) :
    traceTest.eval B n ↔ Matches B (ofNat Trace n) := by
  simp only [traceTest,Formula.eval,Formula.eval_test,Formula.eval_iff',Nat.unpair_pair,
    entry,Matches]
  simp

/-- Input is paired with a certificate and a fuel bound. -/
def run (z : ℕ) : Option ℕ :=
  Code.evaln z.unpair.2.unpair.2 (ofNat Code z.unpair.1)
    (Nat.pair z.unpair.1 z.unpair.2.unpair.1)

theorem run_primrec : Primrec run :=
  let i := Primrec.fst.comp Primrec.unpair
  let u := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
  Code.primrec_evaln.comp (((Primrec.snd.comp u).pair ((Primrec.ofNat Code).comp i)).pair
    (Primrec₂.natPair.comp i (Primrec.fst.comp u)))

def step : Formula :=
  .ex (.both (.neg (Formula.test (fun z => run z = Option.none)
    (Primrec.eq.comp run_primrec (Primrec.const Option.none))))
    (.pre (fun z => (run z).getD 0)
      (Primrec.option_getD.comp run_primrec (Primrec.const 0)) traceTest))

theorem step_eval (B : Rel) (n : ℕ) : step.eval B n ↔ jump B n := by
  simp only [step,Formula.eval,Formula.eval_test,traceTest_eval]
  constructor
  · rintro ⟨a,ha,hm⟩
    cases he : run (Nat.pair n a) with
    | none => exact (ha he).elim
    | some y =>
      rw [he] at hm
      refine ⟨a.unpair.1,ofNat Trace y,Code.evaln_sound (k := a.unpair.2) ?_,hm⟩
      simpa only [run,Nat.unpair_pair,encode_ofNat,Option.mem_def] using he
  · rintro ⟨w,l,hc,hl⟩
    obtain ⟨k,hk⟩ := Code.evaln_complete.mp hc
    have hr : run (Nat.pair n (Nat.pair w k)) = some (encode l) := by
      simpa only [run,Nat.unpair_pair,Option.mem_def] using hk
    exact ⟨Nat.pair w k,by rw [hr]; simp,by simpa [hr] using hl⟩

end Verification

theorem HasTruth.omega {D : Domain} {B : Rel} (h : HasTruth D B) (H : Primitive D) :
    HasOmega D B := by
  obtain ⟨J,hJ,h₀,hs⟩ := h.iterate H Verification.step
  exact ⟨J,hJ,h₀,fun r n => (hs r n).trans (Verification.step_eval _ _)⟩

end Idempotent_Ultrafilters.Higher.Internal.Jump
