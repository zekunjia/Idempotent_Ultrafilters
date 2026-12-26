module

public import Idempotent_Ultrafilters.FcCalibration

/-!
# Two-clause search in degree-two combinatory arithmetic

The hypothesis is the literal projection of the filter formula retaining
only decision and unboundedness. A finite library of defining equations
is enough to carry the strict order test to the offset implementation.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

namespace Search

def project {Γ : Ctx} : Form Γ → Form Γ
  | .and a (.and _ (.and _ (.and b _))) => .and a b
  | _ => .bot

theorem clauses_exact {Γ : Ctx} (u : Var Γ F) :
    project (free (.var u)) = clauses u := rfl

def two : Form [] := .all F (.imp (clauses .here) (.ex F (searches .here)))

end Search

namespace Programs

open Henkin PRCode.Vocabulary

theorem two_clauses {V : PRCode.Vocabulary} (k : V.Core) : Proves V Search.two := by
  apply prove
  intro C d
  rw [Search.two,Chain.holds_all]
  intro u
  apply Chain.holds_imp.mpr
  intro a
  let e : Assignment C.tower [F] := Assignment.cons u C.emptyAssignment
  have r := (d.requirements_iff k e .here).mp a
  apply Chain.proof (e := e) (SmallSearch.search .here
    (H := [SmallSearch.requirements .here]) (List.mem_cons_self ..))
  exact fun t ht => (List.mem_singleton.mp ht).symm ▸ r

theorem machines_two : ∃ H : List (Form []), (∀ q ∈ H, Scheme machines q) ∧
    BasicProof H Search.two := two_clauses machines_ops.toCore

theorem machines_presentation :
    ∃ heads extra, BasicProof (presentation machines heads extra) Search.two := by
  obtain ⟨a,b,d⟩ := common_presentation (V := machines) [Search.two]
    (fun _ h => (List.mem_singleton.mp h).symm ▸ machines_two)
  exact ⟨a,b,d _ (List.mem_singleton_self _)⟩

end Programs
end Idempotent_Ultrafilters.Higher.Fc
