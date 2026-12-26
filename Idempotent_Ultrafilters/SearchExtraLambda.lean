module

public import Idempotent_Ultrafilters.LambdaSKResults

/-!
# Search from two clauses, using the fixed program expansion

Complementary decision and unboundedness are taken directly from the
filter formula. The transition to the offset version of unboundedness
uses the defining programs, without numerical tests as extra premises.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher

namespace Lambda.Search

/-- Keep only the first and fourth conjuncts of a right-associated
five-clause formula. -/
def project {Γ : Ctx} : Form Γ → Form Γ
  | .and a (.and _ (.and _ (.and b _))) => .and a b
  | _ => .bot

theorem clauses_exact {Γ : Ctx} (u : Var Γ F) :
    project (free (.var u)) = clauses u := rfl

def two : Form [] := .all F (.imp (clauses .zero) (.ex F (searches .zero)))

theorem two_local : Low.LocalForm two := by
  obtain ⟨a,_,_,b,_⟩ := Low.free_local (Γ := [F]) (.var .zero)
  obtain ⟨sf,_,t⟩ := Low.searchSentence_local
  exact ⟨sf,⟨a,b⟩,t⟩

end Lambda.Search

namespace PRCode.Vocabulary

open Lambda Lambda.Henkin Lambda.CoreSearch

variable {V : Vocabulary} (k : V.Core)

include k

theorem expanded_clauses {C : Chain .recursion} {Γ : Ctx} {e : Assignment C.tower Γ}
    (u : Var Γ F) :
    C.Holds e ((Search.clauses u).expand V.expansion) ↔ C.Holds e (requirements u) := by
  let x : Term (R::Γ) R := .var .zero
  let w : Term (R::Γ) F := .var (.succ u)
  change C.Holds e (.and (.all R ((mem w x).or (mem w ((Lambda.bar x).expand V.expansion))))
    (.all R (.imp (mem w x) (.all N ((Search.above x.wk (.var .zero)).expand V.expansion)))))
    ↔ C.Holds e (.and (.all R ((mem w x).or (mem w (opposite x))))
      (.all R (.imp (mem w x) (.all N (later x.wk (.var .zero))))))
  rw [Chain.holds_and,Chain.holds_and]
  apply and_congr
  · rw [Chain.holds_all,Chain.holds_all]
    apply forall_congr'
    intro a
    rw [Chain.holds_or,Chain.holds_or]
    apply or_congr Iff.rfl
    simp only [mem,Chain.holds_eq,Chain.val_app,expanded_bar k]
    rfl
  rw [Chain.holds_all,Chain.holds_all]
  apply forall_congr'
  intro a
  rw [Chain.holds_imp,Chain.holds_imp,Chain.holds_all,Chain.holds_all]
  exact imp_congr Iff.rfl (forall_congr' fun n =>
    expanded_later (e := Assignment.cons n (Assignment.cons a e)) k x.wk (.var .zero))

theorem two_clauses : Bare [] (Search.two.expand V.expansion) := by
  apply Proof.gen
  apply Proof.intro
  have d : Bare [((Search.clauses (Γ := [F]) .zero).expand V.expansion)]
      (requirements .zero) := by
    apply (allLogic .recursion).complete
    exact fun _ _ h => (expanded_clauses k .zero).mp (h _ (List.mem_cons_self ..))
  exact .mp (.intro (CoreSearch.search .zero (List.mem_cons_self ..))) d

theorem two_clauses_low : Low.Derive .recursion [] (Search.two.expand V.expansion) :=
  Low.conserve (by simp) (by simp) (Search.two_local.expand _) (two_clauses k)

end PRCode.Vocabulary

namespace Lambda

open PRCode

theorem Search.two_bare : Bare [] (Search.two.expand language) :=
  Vocabulary.two_clauses Vocabulary.labels_tree.toCore

theorem Search.two_low : Low.Derive .recursion [] (Search.two.expand language) :=
  Vocabulary.two_clauses_low Vocabulary.labels_tree.toCore

theorem SK.two_clauses : SK.Derive [] (SK.present Search.two) := SK.compile Search.two_bare

theorem Strict.two_clauses : Strict.Derive [] (Strict.present Search.two) :=
  Strict.normalize Search.two_low

end Lambda
end Idempotent_Ultrafilters.Higher
