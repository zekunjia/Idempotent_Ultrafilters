module

public import Idempotent_Ultrafilters.FcFullTreeCodes
public import Idempotent_Ultrafilters.FcBoundedSyntax
public import Idempotent_Ultrafilters.FcArithmetic

/-! # Fixed-height tree disagreement in the restricted calculus

The external height determines a finite formula. There is no quantifier
over an evaluation table: each internal node is read by a quantifier over
its children, and the input is compared to the entire leaf list.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

variable {Γ : Ctx}

namespace VarTree

open Lambda.Henkin.FixedTree
open Lambda.Henkin.Word (length)

def evalAt : ℕ → {Γ : Ctx} → Term Γ R → Term Γ R → Term Γ N → Form Γ
  | 0, _, c, x, t => leafAt x (c.atNum t)
  | k+1, _, c, x, t =>
    let z := isZero (c.atNum t)
    let p := evalAt k c.wk x.wk (test₂ _ child_pr t.wk (.var .here))
    (z.and (.ex N p)).or (z.neg.and (.all N p))

theorem evalAt_elementary (k : ℕ) {c x : Term Γ R} {t : Term Γ N}
    (hc : Numeric c) (hx : Numeric x) (ht : Numeric t) : Elementary (evalAt k c x t) := by
  induction k generalizing Γ with
  | zero =>
    let l := c.atNum t
    have hl : Numeric l := .app hc ht
    let s : Term (N::Γ) N := test₂ _ entry_pr l.wk (.var .here)
    have hs : Numeric s := .app (.app .prim hl.wk) (.var _)
    have hw : Elementary (wordAt x.wk s) := .all (.imp
      (.imp (.eq (.app (.app .prim (.app .prim hs.wk)) (.var _)) (.num _)) .bot)
      (.eq (.app hx.wk.wk (.var _)) (.app (.app .prim hs.wk) (.var _))))
    exact .ex (.and (.imp (.eq (.app (.app .prim (.app .prim hl.wk)) (.var _))
      (.num _)) .bot) hw)
  | succ k ih =>
    have z : Elementary (isZero (c.atNum t)) := .eq (.app hc ht) (.num _)
    have p := ih hc.wk hx.wk (t := test₂ _ child_pr t.wk (.var .here))
      (.app (.app .prim ht.wk) (.var _))
    exact .imp (.imp (.and z (.ex p)) .bot) (.and (.imp z .bot) (.all p))

private theorem word_iff (x : Term Γ R) (s : Term Γ N) (e : Env Γ) :
    (wordAt x s).holds e ↔ matchesWord (x.eval e).val (s.eval e) := by
  apply forall_congr' (α := ℕ)
  intro i
  change (¬ length (s.wk.eval (push (t := N) i e)) - i = 0 →
    (x.wk.eval (push (t := N) i e)).val i =
      Lambda.Henkin.Word.bit (s.wk.eval (push (t := N) i e)) i) ↔ _
  erw [Term.eval_wk, Term.eval_wk, Nat.sub_eq_zero_iff_le, not_le]

theorem leafAt_iff (x : Term Γ R) (l : Term Γ N) (e : Env Γ) :
    (leafAt x l).holds e ↔ matchesLeaf (x.eval e).val (l.eval e) := by
  apply exists_congr (α := ℕ)
  intro j
  rw [Form.holds, word_iff]
  change (¬ size (l.wk.eval (push (t := N) j e)) - j = 0 ∧
    matchesWord (x.wk.eval (push (t := N) j e)).val
      (entry (l.wk.eval (push (t := N) j e)) j)) ↔ _
  erw [Term.eval_wk, Term.eval_wk, Nat.sub_eq_zero_iff_le, not_le]

theorem evalAt_iff (k : ℕ) (c x : Term Γ R) (t : Term Γ N) (e : Env Γ) :
    (evalAt k c x t).holds e ↔ evaluate k (c.eval e).val (x.eval e).val (t.eval e) := by
  induction k generalizing Γ with
  | zero => exact leafAt_iff _ _ _
  | succ k ih =>
    have step (i : ℕ) :
        (evalAt k c.wk x.wk (test₂ _ child_pr t.wk (.var .here))).holds (push (t := N) i e) ↔
          evaluate k (c.eval e).val (x.eval e).val (child (t.eval e) i) := by
      erw [ih, Term.eval_wk, Term.eval_wk, test₂_eval, Term.eval_wk]
      rfl
    rw [evalAt, Form.holds_or]
    exact or_congr (and_congr Iff.rfl (exists_congr step))
      (and_congr Iff.rfl (forall_congr' step))

end VarTree

def treeSentence (k : ℕ) : Form [] :=
  let u : Term [R,F] F := .var (.there .here)
  let p : Form [R,R,F] := VarTree.evalAt k (.var (.there .here)) (.var .here) (.num 0)
  .all F (.all R (.imp (free u) (disagreement u p)))

theorem tree_counterexample : ∃ k : ℕ, ¬ (treeSentence k).holds emptyEnv := by
  obtain ⟨k,C,hC,hU⟩ := Tree.Full.recursiveUF_code
  let c : Val R := ⟨C,hC.to_comp⟩
  let e : Env [R,F] := push c (push (t := F) recursiveUF emptyEnv)
  let u : Term [R,F] F := .var (.there .here)
  let p : Form [R,R,F] := VarTree.evalAt k (.var (.there .here)) (.var .here) (.num 0)
  have hu := (free_iff u e).mpr recursiveUF_free
  refine ⟨k,?_⟩
  intro d
  obtain ⟨x,hx,bad⟩ := (dis_iff u p e).mp (d recursiveUF c hu)
  exact bad ((hU x hx).trans (VarTree.evalAt_iff k (Γ := [R,R,F]) (.var (.there .here))
    (.var .here) (.num 0) (push (t := R) x e)).symm)

theorem no_tree_disagreement : ∃ k : ℕ, ¬ Derives [] (treeSentence k) := by
  obtain ⟨k,h⟩ := tree_counterexample
  exact ⟨k,fun d => h (sound d)⟩

end Idempotent_Ultrafilters.Higher.Fc.Henkin
