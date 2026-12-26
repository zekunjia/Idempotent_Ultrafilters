module

public import Idempotent_Ultrafilters.SatFormCode
public import Idempotent_Ultrafilters.SatTerms

/-!
# Free variables of arbitrary formula codes

A bounded table computes the list of free occurrences. The quantifier
clause removes every occurrence of the bound index.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Internal.SatLang

def varsStep (_ n : ℕ) (l : List (List ℕ)) : List ℕ :=
  let k := n.unpair.1
  let t := n.unpair.2
  let i := t.unpair.1
  let j := t.unpair.2
  if k < 2 then termVars i ++ termVars j
  else if k = 3 then l.getI t
  else if k = 4 then l.getI i ++ l.getI j
  else if k = 5 then (l.getI j).filter fun a => decide (a ≠ i)
  else termVars t

def vars (n : ℕ) := course varsStep 0 n

theorem vars_pr : Primrec vars := by
  apply Primrec₂.comp (f := course varsStep) _ (Primrec.const 0) Primrec.id
  apply course_pr
  let s := Primrec.snd (α := ℕ) (β := ℕ × List (List ℕ))
  let n := Primrec.unpair.comp (Primrec.fst.comp s)
  let k := Primrec.fst.comp n
  let t := Primrec.snd.comp n
  let i := Primrec.fst.comp (Primrec.unpair.comp t)
  let j := Primrec.snd.comp (Primrec.unpair.comp t)
  let get := Primrec.list_getI (α := List ℕ)
  let l := Primrec.snd.comp s
  let a := get.comp l i
  let b := get.comp l j
  have ne : PrimrecRel (fun x y : ℕ => x ≠ y) := Primrec.eq.not
  exact Primrec.ite (Primrec.nat_lt.comp k (Primrec.const 2))
    (Primrec.list_append.comp (termVars_pr.comp i) (termVars_pr.comp j))
    (Primrec.ite (Primrec.eq.comp k (Primrec.const 3)) (get.comp l t)
    (Primrec.ite (Primrec.eq.comp k (Primrec.const 4)) (Primrec.list_append.comp a b)
    (Primrec.ite (Primrec.eq.comp k (Primrec.const 5)) (ne.listFilter.comp b i)
      (termVars_pr.comp t))))

theorem vars_unfold (n : ℕ) :
    vars n =
      let k := n.unpair.1
      let t := n.unpair.2
      let i := t.unpair.1
      let j := t.unpair.2
      if k < 2 then termVars i ++ termVars j
      else if k = 3 then vars t
      else if k = 4 then vars i ++ vars j
      else if k = 5 then (vars j).filter fun a => decide (a ≠ i)
      else termVars t := by
  obtain ⟨k,t,rfl⟩ : ∃ k t, Nat.pair k t = n := ⟨_,_,Nat.pair_unpair n⟩
  change varsStep 0 _ (history varsStep 0 _) = _
  simp only [varsStep,Nat.unpair_pair]
  by_cases h : k < 2
  · simp [h]
  have ht := Jump.Prefix.operand t (k := k) (by omega)
  have hi := (Nat.left_le_pair _ _).trans_lt
    (show Nat.pair t.unpair.1 t.unpair.2 < Nat.pair k t by rwa [Nat.pair_unpair])
  have hj := (Nat.right_le_pair _ _).trans_lt
    (show Nat.pair t.unpair.1 t.unpair.2 < Nat.pair k t by rwa [Nat.pair_unpair])
  simp only [vars,history_get varsStep 0 ht,history_get varsStep 0 hi,history_get varsStep 0 hj]

@[simp] theorem vars_eqn (t u : ℕ) : vars (eqn t u) = termVars t ++ termVars u := by
  rw [vars_unfold]
  simp [eqn]

@[simp] theorem vars_less (t u : ℕ) : vars (less t u) = termVars t ++ termVars u := by
  rw [vars_unfold]
  simp [less]

theorem vars_default (k t : ℕ) (h : k = 2 ∨ 6 ≤ k) : vars (Nat.pair k t) = termVars t := by
  rw [vars_unfold]
  simp only [Nat.unpair_pair]
  split_ifs <;> first | rfl | omega

@[simp] theorem vars_pred (t : ℕ) : vars (pred t) = termVars t :=
  vars_default _ _ (Or.inl rfl)

@[simp] theorem vars_neg (p : ℕ) : vars (neg p) = vars p := by
  rw [vars_unfold]
  simp [neg]

@[simp] theorem vars_both (p q : ℕ) : vars (both p q) = vars p ++ vars q := by
  rw [vars_unfold]
  simp [both]

@[simp] theorem vars_quant (i p : ℕ) :
    vars (quant i p) = (vars p).filter fun j => decide (j ≠ i) := by
  rw [vars_unfold]
  simp [quant]

end Idempotent_Ultrafilters.Higher.Internal.SatLang
