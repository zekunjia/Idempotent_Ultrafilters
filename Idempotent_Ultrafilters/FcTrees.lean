module

public import Idempotent_Ultrafilters.FcArithmetic

/-!
# Bounded-height descriptions in the combinator language

Each external natural height determines a finite typed formula. Branching
is countable, represented by ordinary number quantification. The child
code is an actual term built from a primitive recursive address function
and the two available combinators.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

open Ty Term

variable {Γ : Ctx}

def child (c : Term Γ R) (i : Term Γ N) : Term Γ R :=
  let a := bin (fun m j => Nat.pair m j + 1)
    (Primrec.succ.comp (Primrec₂.natPair.comp Primrec.fst Primrec.snd)).to₂
  dist (constant 0 c) (app 0 R a i)

theorem child_eval (c : Term Γ R) (i : Term Γ N) (e : Env Γ) (j : ℕ) :
    ((child c i).eval e).val j = (c.eval e).val (Nat.pair (i.eval e) j + 1) := rfl

def leaf (n : Term Γ N) (x : Term Γ R) : Form Γ :=
  let k := test₂ Nat.sub Primrec.nat_sub n (.num 2)
  let l := (un (fun a => a.unpair.1) (Primrec.fst.comp Primrec.unpair)).atNum k
  let r := (un (fun a => a.unpair.2) (Primrec.snd.comp Primrec.unpair)).atNum k
  (isZero n).or (.and (Form.eq n (.num 1)).neg
    ((isZero (x.atNum l)).iff (isZero r)))

theorem leaf_eq (k : ℕ) (f : ℕ → ℕ) :
    (k = 0 ∨ (¬ k = 1) ∧
      (f (k-2).unpair.1 = 0 ↔ (k-2).unpair.2 = 0)) ↔ Tree.leaf k (zeros f) := by
  match k with
  | 0 => simp [Tree.leaf]
  | 1 => simp [Tree.leaf]
  | k+2 => simp [Tree.leaf,zeros]

theorem leaf_eval (n : Term Γ N) (x : Term Γ R) (e : Env Γ) :
    (leaf n x).holds e ↔ Tree.leaf (n.eval e) (zeros (x.eval e).val) := by
  rw [leaf,Form.holds_or,Form.holds,Form.holds_neg,Form.holds_iff]
  exact leaf_eq (n.eval e) (x.eval e).val

def evalTree : (r : ℕ) → {Γ : Ctx} → Term Γ R → Term Γ R → Form Γ
  | 0, _, c, x => leaf (c.atNum (.num 0)) x
  | r+1, _, c, x =>
    let p := evalTree r (child c.wk (.var .here)) x.wk
    let a := isZero (c.atNum (.num 0))
    .and (.imp a (.ex N p)) (.imp a.neg (.all N p))

theorem evalTree_iff (r : ℕ) (c x : Term Γ R) (e : Env Γ) :
    (evalTree r c x).holds e ↔ Tree.evaluate r (c.eval e).val (zeros (x.eval e).val) := by
  induction r generalizing Γ with
  | zero => exact leaf_eval _ _ _
  | succ r ih =>
    have h (i : Val N) :
        (evalTree r (child c.wk (.var .here)) x.wk).holds (push i e) ↔
          Tree.evaluate r (fun j => (c.eval e).val (Nat.pair i j + 1)) (zeros (x.eval e).val) := by
      refine (ih _ _ _).trans ?_
      have hc : ((child c.wk (.var .here)).eval (push i e)).val =
          (fun j => (c.eval e).val (Nat.pair i j + 1)) := by
        funext j
        exact congrArg (fun d : Val R => d.val (Nat.pair i j + 1)) (c.eval_wk i e)
      exact Iff.of_eq (congr (congrArg (Tree.evaluate r) hc)
        (congrArg (fun d : Val R => zeros d.val) (x.eval_wk i e)))
    rw [evalTree,Form.holds,Form.holds,Form.holds,Form.holds,Form.holds_neg,Form.holds]
    change (((c.eval e).val (0:ℕ) = 0 → _) ∧ ((¬ (c.eval e).val (0:ℕ) = 0) → _)) ↔ _
    by_cases he : (c.eval e).val (0:ℕ) = 0 <;> simp [he,Tree.evaluate,h] <;> rfl

def instanceTree (r : ℕ) : Form [] :=
  let u : Term [F] F := .var .here
  let c : Term [R,F] R := .var .here
  .all F (.imp (free u) (.all R (Dis u.wk (evalTree r c.wk (.var .here)))))

theorem no_tree_disagreement : ∃ r : ℕ, ¬ Derives [] (instanceTree r) := by
  obtain ⟨r,C,hC,hU⟩ := Tree.recursiveUF_code
  let c : Val R := ⟨C,hC.to_comp⟩
  let u : Val F := recursiveUF
  let e : Env [F] := push u emptyEnv
  have hu := (free_iff (.var .here) e).mpr recursiveUF_free
  refine ⟨r,?_⟩
  intro d
  obtain ⟨x,_,hx⟩ := (dis_iff _ _ _).mp (sound d u hu c)
  apply hx
  exact (hU x).trans (evalTree_iff r (Γ := [R,R,F]) (.var (.there .here)) (.var .here)
    (push (t := R) x (push c e))).symm

end Idempotent_Ultrafilters.Higher.Fc
