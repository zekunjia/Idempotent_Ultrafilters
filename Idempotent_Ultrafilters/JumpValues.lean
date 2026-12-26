module

public import Idempotent_Ultrafilters.JumpOracle

/-!
# Primitive recursive evaluation of elementary terms and prefix parsing

Term values are tabulated in increasing code order. Formula lengths are
read from a stack built by folding the prefix string from the right.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Internal.Jump.Prefix

open Truth (Term Expr Program)

/-- Evaluate an instruction assuming all strictly smaller codes have
already been evaluated at the current assignment. -/
def op (n c : ℕ) (v : List ℕ) : ℕ :=
  let tag := c.unpair.1
  let u := c.unpair.2
  let l := v.getI u.unpair.1
  let r := v.getI u.unpair.2
  if tag = 0 then n
  else if tag = 1 then u
  else if tag = 2 then l + r
  else if tag = 3 then l * r
  else if tag = 4 then Nat.pair l r
  else if tag = 5 then (v.getI u).unpair.1
  else (v.getI u).unpair.2

theorem op_pr : Primrec (fun z : ℕ × ℕ × List ℕ => op z.1 z.2.1 z.2.2) := by
  let c := Primrec.unpair.comp (Primrec.fst.comp (Primrec.snd (α := ℕ) (β := ℕ × List ℕ)))
  let v := Primrec.snd.comp (Primrec.snd (α := ℕ) (β := ℕ × List ℕ))
  let tag := Primrec.fst.comp c
  let u := Primrec.snd.comp c
  let l := Primrec.list_getI.comp v (Primrec.fst.comp (Primrec.unpair.comp u))
  let r := Primrec.list_getI.comp v (Primrec.snd.comp (Primrec.unpair.comp u))
  let d := Primrec.unpair.comp (Primrec.list_getI.comp v u)
  exact Primrec.ite (Primrec.eq.comp tag (Primrec.const 0)) Primrec.fst
    (Primrec.ite (Primrec.eq.comp tag (Primrec.const 1)) u
    (Primrec.ite (Primrec.eq.comp tag (Primrec.const 2)) (Primrec.nat_add.comp l r)
    (Primrec.ite (Primrec.eq.comp tag (Primrec.const 3)) (Primrec.nat_mul.comp l r)
    (Primrec.ite (Primrec.eq.comp tag (Primrec.const 4)) (Primrec₂.natPair.comp l r)
    (Primrec.ite (Primrec.eq.comp tag (Primrec.const 5)) (Primrec.fst.comp d)
      (Primrec.snd.comp d))))))

def values (n : ℕ) : ℕ → List ℕ :=
  Nat.rec [] (fun c v => v ++ [op n c v])

theorem values_pr : Primrec₂ values :=
  Primrec.nat_rec (g := fun n z => z.2 ++ [op n z.1 z.2]) (Primrec.const [])
    (Primrec.list_concat.comp (Primrec.snd.comp Primrec.snd) op_pr).to₂

theorem values_length (n k : ℕ) : (values n k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (values n k ++ [_]).length = _
    simp [ih]

def value (n c : ℕ) := op n c (values n c)

theorem value_pr : Primrec₂ value :=
  (op_pr.comp (Primrec.fst.pair (Primrec.snd.pair (values_pr.comp Primrec.fst Primrec.snd)))).to₂

theorem earlier (n : ℕ) {i k : ℕ} (h : i < k) : (values n k).getI i = value n i := by
  induction k with
  | zero => omega
  | succ k ih =>
    change (values n k ++ [value n k]).getI i = _
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · rw [List.getI_eq_getElem?_getD, List.getElem?_append_left (by rwa [values_length]),
        ← List.getI_eq_getElem?_getD, ih h]
    · rw [List.getI_append_right _ _ _ (by rw [values_length]), values_length,Nat.sub_self]
      rfl

theorem operand {k : ℕ} (u : ℕ) (h : 0 < k) : u < Nat.pair k u :=
  (Nat.right_le_pair 0 u).trans_lt (Nat.pair_lt_pair_left _ h)

theorem value_eq (t : Term) (n : ℕ) : value n t.code = t.val n := by
  induction t with
  | arg | num => simp [value,op,Term.val,Term.code]
  | add t u ih jh | mul t u ih jh | pair t u ih jh =>
    have hl {k : ℕ} (h : 0 < k) : t.code < Nat.pair k (Nat.pair t.code u.code) :=
      (Nat.left_le_pair _ _).trans_lt (operand _ h)
    have hr {k : ℕ} (h : 0 < k) : u.code < Nat.pair k (Nat.pair t.code u.code) :=
      (Nat.right_le_pair _ _).trans_lt (operand _ h)
    rw [value,Term.code]
    simp [op,Term.val, earlier,hl,hr,ih,jh]
  | left t ih | right t ih =>
    rw [value,Term.code]
    simp [op,Term.val, earlier,operand,ih]

def shift (a : ℕ × ℕ) (l : List ℕ) :=
  if a.1 < 5 then 1 :: l
  else if a.1 = 6 then (l.getI 0 + l.getI 1 + 1) :: l.tail.tail
  else (l.getI 0 + 1) :: l.tail

theorem shift_pr : Primrec₂ shift := by
  let k := Primrec.fst.comp (Primrec.fst (α := ℕ × ℕ) (β := List ℕ))
  let l := Primrec.snd (α := ℕ × ℕ) (β := List ℕ)
  let i := Primrec.list_getI.comp l (Primrec.const 0)
  let j := Primrec.list_getI.comp l (Primrec.const 1)
  let r := Primrec.list_tail.comp l
  exact (Primrec.ite (Primrec.nat_lt.comp k (Primrec.const 5))
    (Primrec.list_cons.comp (Primrec.const 1) l)
    (Primrec.ite (Primrec.eq.comp k (Primrec.const 6))
      (Primrec.list_cons.comp (Primrec.succ.comp (Primrec.nat_add.comp i j))
        (Primrec.list_tail.comp r))
      (Primrec.list_cons.comp (Primrec.succ.comp i) r))).to₂

theorem fold_eq (p : Expr) (l : List ℕ) :
    p.code.foldr shift l = p.code.length :: l := by
  induction p generalizing l with
  | eq | lt | probe | prev | switched => rfl
  | neg p ih | ex p ih | atArg _ p ih =>
    simp only [Expr.code,List.foldr_cons,ih,List.length_cons]
    rfl
  | conj p q ih jh =>
    simp only [Expr.code,List.foldr_cons,List.foldr_append,ih,jh,List.length_cons,List.length_append]
    rfl

def span (l : Program) : ℕ := (l.foldr shift []).getI 0

theorem span_pr : Primrec span :=
  Primrec.list_getI.comp (Primrec.list_foldr (h := fun _ z => shift z.1 z.2) Primrec.id
    (Primrec.const []) (shift_pr.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂) (Primrec.const 0)

theorem span_eq (p : Expr) (l : Program) : span (p.code ++ l) = p.code.length := by
  rw [span,List.foldr_append,fold_eq]
  rfl

end Idempotent_Ultrafilters.Higher.Internal.Jump.Prefix
