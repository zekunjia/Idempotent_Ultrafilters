module

public import Idempotent_Ultrafilters.ArithmeticMinimalDetect
public import Idempotent_Ultrafilters.LambdaStrictNormalize
public import Idempotent_Ultrafilters.LambdaSKCompiler

/-! # A single quantifier-free choice instance after detection -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Minimal

open Henkin Search CoreSearch

variable {Γ : Ctx} {H : List (Form Γ)} {L : Logic}

private theorem collect (n : L.allow N) {p : Form Γ} {q : Form (N::Γ)}
    (e : L.derives H (.imp p (.ex N q))) :
    L.derives H (.ex N (.imp p.wk q)) := by
  let b := Form.ex N (.imp p.wk q)
  apply L.classical
  have a : L.derives (b.neg::H) p := by
    apply L.classical
    apply L.mp (L.add L.first)
    apply L.witness n .zero
    change L.derives _ (.imp (p.wk.inst .zero) (q.inst .zero))
    rw [Form.drop_wk]
    exact L.intro (L.explode (L.mp (L.add L.first) L.first))
  apply L.obtain n (L.mp (L.add e) a)
  apply L.mp (L.add (L.hyp (H := up (b.neg::H) N) (p := b.wk.neg)
    (List.mem_map.mpr ⟨_,List.mem_cons_self ..,rfl⟩)))
  change L.derives _ (.ex N ((Form.imp p.wk q).subst (Subst.lift
    (fun v => .var (Var.succ (τ := N) v)))))
  apply L.witness n (.var .zero)
  rw [Form.inst_up]
  exact L.intro (L.add L.first)

/-- In any logical calculus with the specified resources the totality
premise of choice is derivable without any choice rule. -/
theorem Resources.total_tests (k : Resources L) (s : Resources.Tests L) {u : Var Γ F}
    (r : L.derives H (s.premise u)) :
    L.derives H (.all R (.ex N (Search.matrix u))) := by
  apply L.gen k.real
  exact collect k.num (L.left (k.detect s (s.weaken r) .zero))

theorem Resources.total (k : Resources L) {u : Var Γ F}
    (r : L.derives H (requirements u)) :
    L.derives H (.all R (.ex N (Search.matrix u))) :=
  k.total_tests k.offsetTests r

/-- The only choice use can be isolated as a *premise* of the
derivation. No other choice or induction scheme occurs in the budget. -/
theorem Resources.search_tests (k : Resources L) (s : Resources.Tests L) {u : Var Γ F}
    (r : L.derives H (s.premise u)) (c : L.derives H (choice R (Search.matrix u))) :
    L.derives H (.ex F (searches .zero)) := by
  have d : L.derives H (.ex F (selected (.succ u) .zero)) := L.mp c (k.total_tests s r)
  apply L.obtain k.fn d
  apply L.witness k.fn (.var .zero)
  change L.derives _ (searches .zero)
  apply L.gen k.real
  have b : L.derives (up (selected (.succ u) .zero::up H F) R)
      (selected (.succ (.succ u)) (.succ .zero)) :=
    L.hyp (List.mem_map.mpr ⟨_,List.mem_cons_self ..,rfl⟩)
  have e : L.derives (up (selected (.succ u) .zero::up H F) R)
      (s.premise (.succ (.succ u))) :=
    s.weaken (L.add (s.weaken r))
  exact L.intro (L.mp (L.add (L.spec k.real (.var .zero) b))
    (L.mp (L.add (L.right (k.detect s e .zero))) L.first))

theorem Resources.search (k : Resources L) {u : Var Γ F}
    (r : L.derives H (requirements u)) (c : L.derives H (choice R (Search.matrix u))) :
    L.derives H (.ex F (searches .zero)) :=
  k.search_tests k.offsetTests r c

def conditional (u : Var Γ F) :=
  Form.imp (requirements u) (.imp (choice R (Search.matrix u)) (.ex F (searches .zero)))

theorem Resources.conditional (k : Resources L) (u : Var Γ F) :
    L.derives [] (Minimal.conditional u) :=
  L.intro (L.intro (k.search (L.add L.first) L.first))

theorem low_search (u : Var Γ F) :
    Low.Derive .recursion [requirements u] (.ex F (searches .zero)) :=
  low_resources.search (Low.Derive.hyp (List.mem_cons_self ..))
    (.ac _ (matrix_qf _))

theorem strict_search (u : Var Γ F) :
    Strict.Derive [Strict.translate (requirements u)]
      (Strict.translate (.ex F (searches .zero))) :=
  Strict.normalize (low_search u)

theorem combinator_search (u : Var Γ F) :
    SK.Derive [SK.translate (requirements u)] (SK.translate (.ex F (searches .zero))) :=
  SK.compile (low_search u).toProves

end Idempotent_Ultrafilters.Higher.Lambda.Minimal
