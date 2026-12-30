module

public import Idempotent_Ultrafilters.SecondBridgeSignature
public import Idempotent_Ultrafilters.SecondBridgePartition

/-! # Separate positive and negative queries, including nonstandard finite lists -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Bridge

open Lambda.Henkin Internal.Jump.Verification PRCode Programs

variable {S : System} {M : Model S.Num} (h : Sound S M)

def search (S : System) (M : Model S.Num) (Y : Set S.Num) (e x : S.Num) : Prop :=
  ∃ u, S.un Frame.stopped_pr (S.pair (M.binary toDiag e x) u) ≠ S.zero ∧
    Agrees M (· ∈ Y) (S.un Frame.output_pr (S.pair (M.binary toDiag e x) u))

include h

theorem Sound.list_test (Y : Set S.Num) (t : S.Num) :
    Agrees M (· ∈ Y) t ↔ S.oracle Y traceTest t := by
  rw [agrees_iff h.arith]
  simp only [traceTest,Internal.Jump.Formula.iff',System.oracle,not_exists]
  refine forall_congr' fun i => ?_
  change _ ↔ ¬(S.un Frame.markRange_pr (S.pair t i) = S.zero ∧
    ¬(¬(S.un Frame.traceKey_pr (S.pair t i) ∈ Y ∧ ¬S.un Frame.markYes_pr (S.pair t i) = S.zero) ∧
    ¬(S.un Frame.markYes_pr (S.pair t i) = S.zero ∧ ¬S.un Frame.traceKey_pr (S.pair t i) ∈ Y)))
  rw [h.inside,h.pair,h.zero,h.key,h.yes]
  tauto

theorem Sound.reverse (Y : Set S.Num) (e x : S.Num) :
    search S M Y e x ↔ S.oracle Y step (M.binary toDiag e x) := by
  unfold search
  simp only [h.list_test]
  rfl

theorem Sound.forward (Y : Set S.Num) (e x : S.Num) :
    search S M Y (M.unary fromDiag e) x ↔ S.oracle Y step e := by
  rw [h.reverse,to_from h.arith]

omit h in
theorem search_std (D : Set (Set ℕ)) (Y : Set ℕ) (e x : ℕ) :
    search (System.onNaturals D) standard Y e x ↔ Internal.Jump.Lists.stops (· ∈ Y) e x := by
  exact ((natural_sound D).reverse Y e x).trans <|
    (Oracle.oracle_standard D Y step _).trans ((step_eval _ _).trans (to_std _ _ _))

end Idempotent_Ultrafilters.Higher.Second.Bridge
