module

public import Idempotent_Ultrafilters.ArithmeticBudgetTail
public import Idempotent_Ultrafilters.ArithmeticMinimalSearch

/-!
# One-choice search from the literal decision and strict-tail clauses

The quantifier-free choice instance can be left as an explicit premise.
The derivation is uniform in the rest of the vocabulary and observes
the complement at numerical arguments only.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Minimal

open Henkin CoreSearch Search Term

variable {Γ : Ctx} {H : List (Form Γ)} {L : Logic}

def Resources.strictTests (k : Resources L) : Resources.Tests L where
  premise := inputs
  shift _ := rfl
  offset r x d j := by
    apply k.offset_tail
    have g : L.derives _ (.ex N (.and (isZero ((subtraction.app (.var .zero)).app j.wk)).neg
        (isZero ((x.wk.wk.subst (Subst.lift (Subst.single j))).app (.var .zero))))) :=
      L.spec k.num j (L.mp (L.spec k.real x (L.right r)) d)
    rwa [drop_middle] at g
  alternative r v d :=
    ⟨invert (scan (.var v)),L.mp (L.spec k.real (scan (.var v)) (L.left r)) d,
      fun {_} i => k.literal_clash (scan (.var (.succ v))) i⟩

variable {V : PRCode.Vocabulary} (c : V.Core)
include c

theorem Resources.strict_search (k : Resources L) {u : Var Γ F}
    (h : L.derives H ((clauses u).expand V.expansion))
    (a : L.derives H (choice R (matrix u))) :
    L.derives H (.ex F (searches .zero)) := by
  rw [inputs_exact c] at h
  exact k.search_tests k.strictTests h a

theorem Resources.strict_certificate (k : Resources L) (u : Var Γ F) :
    L.derives [] (.imp ((clauses u).expand V.expansion)
      (.imp (choice R (matrix u)) (.ex F (searches .zero)))) :=
  L.intro (L.intro (k.strict_search c (L.add L.first) L.first))

theorem strict_tail_search (u : Var Γ F) :
    Low.Derive .recursion [(clauses u).expand V.expansion] (.ex F (searches .zero)) :=
  low_resources.strict_search c (Low.Derive.hyp (List.mem_cons_self ..))
    (.ac _ (matrix_qf _))

end Idempotent_Ultrafilters.Higher.Lambda.Minimal
