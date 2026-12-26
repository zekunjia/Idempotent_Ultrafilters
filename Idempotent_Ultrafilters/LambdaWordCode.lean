module

public import Idempotent_Ultrafilters.InternalStrings
public import Idempotent_Ultrafilters.LambdaArithmetic

/-!
# A primitive recursive bijection between numbers and bit strings

The empty string is zero. Nonempty strings have code one plus the
binary pairing of the first bit with the tail code. A table of all
smaller inputs implements the decoder by primitive recursion.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Word

def push (b : Bool) (n : ℕ) := 2 * n + b.toNat + 1

def code (u : Internal.Word) : ℕ := u.foldr push 0

@[simp] theorem code_nil : code [] = 0 := rfl

theorem code_cons (b : Bool) (u : Internal.Word) :
    code (b :: u) = 2 * code u + b.toNat + 1 := rfl

theorem code_pr : Primrec code := by
  have p : Primrec₂ push :=
    (Primrec.succ.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
      ((Primrec.dom_bool Bool.toNat).comp Primrec.fst))).to₂
  exact Primrec.list_foldr (h := fun _ z => push z.1 z.2) Primrec.id
    (Primrec.const 0) (p.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂

def next (n : ℕ) (a : List Internal.Word) : Internal.Word :=
  (n % 2 == 1) :: a.getI (n / 2)

private theorem next_pr : Primrec₂ next :=
  (Primrec.list_cons.comp
    (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)) (Primrec.const 1))
    (Primrec.list_getI.comp Primrec.snd
      (Primrec.nat_div.comp Primrec.fst (Primrec.const 2)))).to₂

def table : ℕ → List Internal.Word := Nat.rec [[]] (fun n a => a ++ [next n a])

private theorem table_pr : Primrec table :=
  Primrec.nat_rec₁ [[]] (Primrec.list_concat.comp Primrec.snd next_pr).to₂

private theorem table_length (n : ℕ) : (table n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (table n ++ [_]).length = _
    simp [ih]

def word (n : ℕ) := (table n).getI n

theorem word_pr : Primrec word := Primrec.list_getI.comp table_pr Primrec.id

private theorem earlier {m n : ℕ} (h : m ≤ n) : (table n).getI m = word m := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    change (table n ++ [_]).getI m = _
    rw [List.getI_eq_getElem?_getD,List.getElem?_append_left (by rw [table_length]; omega),
      ← List.getI_eq_getElem?_getD,ih]

@[simp] theorem word_zero : word 0 = [] := rfl

theorem word_succ (n : ℕ) : word (n+1) = (n % 2 == 1) :: word (n / 2) := by
  change (table n ++ [next n (table n)]).getI (n+1) = _
  rw [List.getI_append_right _ _ _ (by rw [table_length]),table_length,Nat.sub_self]
  change next n (table n) = _
  rw [next,earlier (Nat.div_le_self _ _)]

@[simp] theorem word_code (u : Internal.Word) : word (code u) = u := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [code_cons,word_succ,show (2 * code u + b.toNat) / 2 = code u by
      cases b <;> simp; omega,ih]
    congr 1
    cases b <;> simp

@[simp] theorem code_word (n : ℕ) : code (word n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [word_succ,code_cons,ih _ (show n / 2 < n + 1 by omega)]
      have eq : (n % 2 == 1).toNat = n % 2 := by
        rcases Nat.mod_two_eq_zero_or_one n with e|e <;> rw [e] <;> rfl
      rw [eq]
      omega

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Word
