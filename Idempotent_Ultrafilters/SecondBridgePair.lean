module

public import Idempotent_Ultrafilters.SecondBridgeZero

/-! # A self-addressed generator for the paired list tower -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Bridge

open Lambda Lambda.Henkin Internal.Jump.Verification
open PRCode (Model)
open scoped Classical

variable {S : System} {M : Model S.Num} (s : S.Base) (b : Tables.Base S.carrier)
  (h : Sound S M) (a : ∀ t ∈ Frame.pairedMachine.program.tests, FiniteTest.Valid S.carrier t)

include h a in
theorem pair_program (Y : S.Num → Prop) (x : S.Num) :
    route s b M atPair Y ((s.model b).pair x (root M)) ↔
      ∃ w, (s.model b).jump Y traceTest ((s.model b).pairedTrace ((s.model b).pair x w)) := by
  unfold route
  have p : (s.model b).pair = M.pair := h.pair
  erw [pair_route,p,h.arith.right_pair,h.arith.left_pair,to_paired h.arith,
    ← h.frm_num s b,← h.frm_index s b]
  refine (Frame.pairedMachine.generate (s.model b) a Y x).trans (exists_congr fun w => ?_)
  erw [(s.model b).paired_value,p]

noncomputable def pairAccess [(s.model b).ShortTraces] :
    (s.model b).Access (route s b M atPair) where
  project i := (s.model b).pair
    ((s.model b).pair (root M) ((s.model b).pair (s.model b).zero i)) (root M)
  stage := (s.model b).queryAt (root M)
  first := ((Frame.Poly.const _).pair ((Frame.Poly.const _).pair Frame.Poly.last)).pair
    (Frame.Poly.const _)
  later := ((Frame.Poly.const _).pair
    ((Frame.Poly.const _).pair (Frame.Poly.last.wk.pair Frame.Poly.last))).pair (Frame.Poly.const _)
  projects Y i := by
    erw [pair_program s b h a]
    simp [Frame.pairedTrace,Frame.trace_one_yes]
  initial Y z := by
    have : Nonempty (s.model b).Num := ⟨(s.model b).zero⟩
    erw [Frame.queryAt,pair_program s b h a]
    simp [Frame.pairedTrace,Frame.succ_ne_zero,Frame.trace_one_yes]
  advance Y r z := by
    erw [Frame.queryAt,pair_program s b h a]
    have d : (s.model b).unary Primrec.pred ((s.model b).succ r) = r :=
      b.predecessor r S.zero S.zero S.zero
    simp only [Frame.pairedTrace,Frame.left_pair,Frame.right_pair,
      ite_eq_right ((s.model b).succ_ne_zero _),d,Frame.emit_iff]

end Idempotent_Ultrafilters.Higher.Second.Bridge
