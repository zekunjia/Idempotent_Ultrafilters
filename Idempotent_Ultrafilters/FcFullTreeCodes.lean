module

public import Idempotent_Ultrafilters.FcFullTreeLeaves
public import Idempotent_Ultrafilters.LambdaEnrichedDepth

/-! # Converting prefix addresses and labels for a recursive tree -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Tree.Full

open Lambda.Henkin
open Lambda.Henkin.Frame.VarTree (depth depth_pr depth_child)

/-- Remove the last edge of the prefix, prepending it to the suffix. -/
def shift (p : ℕ × ℕ) :=
  let z := (p.1-1).unpair
  (z.1, FixedTree.child z.2 p.2)

theorem shift_pr : Primrec shift := by
  have d : Primrec (fun p : ℕ × ℕ => (p.1-1).unpair) :=
    Primrec.unpair.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1))
  exact (Primrec.fst.comp d).pair (FixedTree.child_pr.comp (Primrec.snd.comp d) Primrec.snd)

/-- Prefixes are numbered from the root down; suffixes are numbered by
the child and then the rest of the path. -/
def address (t j : ℕ) := (shift^[depth t] (t,j)).2

theorem address_pr : Primrec₂ address := by
  have it : Primrec₂ (fun p : ℕ × ℕ => fun n : ℕ => shift^[n] p) := by
    refine (Primrec.nat_rec (g := fun _ z => shift z.2) (Primrec.id (α := ℕ × ℕ))
      (shift_pr.comp (Primrec.snd.comp Primrec.snd)).to₂).of_eq ?_
    intro p n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact congrArg shift ih
  exact (Primrec.snd.comp (it.comp Primrec.id (depth_pr.comp Primrec.fst))).to₂

theorem address_root (j : ℕ) : address 0 j = j := by rw [address, depth]; rfl

theorem address_child (t i j : ℕ) :
    address (FixedTree.child t i) j = address t (FixedTree.child i j) := by
  have step : shift (FixedTree.child t i,j) = (t,FixedTree.child i j) := by
    simp [shift, FixedTree.child]
  rw [address, depth_child, Function.iterate_succ_apply, step]
  rfl

def translate (r : ℕ) (c : ℕ → ℕ) (t : ℕ) :=
  let n := c (address t 0)
  if depth t = r then leafLabel n else n

theorem translate_pr (r : ℕ) {c : ℕ → ℕ} (hc : Primrec c) : Primrec (translate r c) := by
  have a := hc.comp (address_pr.comp Primrec.id (Primrec.const 0))
  exact Primrec.ite (Primrec.eq.comp depth_pr (Primrec.const r)) (leafLabel_pr.comp a) a

theorem translate_at (r : ℕ) (c : ℕ → ℕ) {x : ℕ → ℕ} (hx : ∀ i, x i ≤ 1)
    (k t : ℕ) (h : depth t + k = r) :
    FixedTree.evaluate k (translate r c) x t ↔
      evaluate k (fun j => c (address t j)) (zeros x) := by
  induction k generalizing t with
  | zero =>
    change FixedTree.matchesLeaf x (translate r c t) ↔ _
    rw [show translate r c t = leafLabel (c (address t 0)) from ite_eq_left h]
    exact leafLabel_iff hx _
  | succ k ih =>
    have step (i : ℕ) :
        FixedTree.evaluate k (translate r c) x (FixedTree.child t i) ↔
          evaluate k (fun j => c (address t (Nat.pair i j + 1))) (zeros x) := by
      rw [ih (FixedTree.child t i) (by rw [depth_child]; omega)]
      simp only [address_child]
      rfl
    have e : translate r c t = c (address t 0) := ite_eq_right (by omega)
    rw [FixedTree.evaluate, Internal.FiniteTree.node, e, evaluate]
    simp only [step]
    split <;> simp [*]

theorem translate_iff (r : ℕ) (c : ℕ → ℕ) {x : ℕ → ℕ} (hx : ∀ i, x i ≤ 1) :
    FixedTree.evaluate r (translate r c) x 0 ↔ evaluate r c (zeros x) := by
  simpa only [address_root] using translate_at r c hx r 0 (by rw [depth, Nat.zero_add])

theorem recursiveUF_code :
    ∃ (r : ℕ) (c : ℕ → ℕ), Primrec c ∧ ∀ f : recursiveReals.Real,
      (∀ i, f.val i ≤ 1) → (recursiveUF f = 0 ↔ FixedTree.evaluate r c f.val 0) := by
  obtain ⟨r,c,hc,he⟩ := Tree.recursiveUF_code
  exact ⟨r,translate r c,translate_pr r hc,fun f hf => (he f).trans (translate_iff r c hf).symm⟩

end Idempotent_Ultrafilters.Higher.Tree.Full
