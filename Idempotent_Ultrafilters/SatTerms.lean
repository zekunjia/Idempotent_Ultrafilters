module

public import Idempotent_Ultrafilters.SatTermsCourse

/-!
# Total numerical coding of elementary arithmetic terms

The first projection of a code is an instruction tag. Unknown tags and
unused numeral payloads evaluate to zero and have no free variables.
Variable lists retain multiplicities and the order of occurrences.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Internal.SatLang

open Denumerable
open Jump.Prefix (operand)

def var (i : ℕ) := Nat.pair 0 i
def zero := Nat.pair 1 0
def succ (a : ℕ) := Nat.pair 2 a
def add (a b : ℕ) := Nat.pair 3 (Nat.pair a b)
def mul (a b : ℕ) := Nat.pair 4 (Nat.pair a b)

def read (s i : ℕ) := (ofNat (List ℕ) s).getI i

theorem var_pr : Primrec var := Primrec₂.natPair.comp (Primrec.const 0) Primrec.id
theorem zero_pr {α : Type} [Primcodable α] : Primrec (fun _ : α => zero) := Primrec.const _
theorem succ_pr : Primrec succ := Primrec₂.natPair.comp (Primrec.const 2) Primrec.id
theorem add_pr : Primrec₂ add :=
  (Primrec₂.natPair.comp (Primrec.const 3) (Primrec₂.natPair.comp Primrec.fst Primrec.snd)).to₂
theorem mul_pr : Primrec₂ mul :=
  (Primrec₂.natPair.comp (Primrec.const 4) (Primrec₂.natPair.comp Primrec.fst Primrec.snd)).to₂
theorem read_pr : Primrec₂ read :=
  (Primrec.list_getI.comp ((Primrec.ofNat (List ℕ)).comp Primrec.fst) Primrec.snd).to₂

def evalOp (s t : ℕ) (v : List ℕ) :=
  let k := t.unpair.1
  let i := t.unpair.2
  let x := v.getI i.unpair.1
  let y := v.getI i.unpair.2
  if k = 0 then read s i
  else if k = 2 then Nat.succ (v.getI i)
  else if k = 3 then x + y
  else if k = 4 then x * y
  else 0

def termVal (s t : ℕ) := course evalOp s t

theorem termVal_pr : Primrec₂ termVal := by
  apply course_pr (op := evalOp)
  let args := Primrec.snd (α := ℕ) (β := ℕ × List ℕ)
  let instr := Primrec.unpair.comp (Primrec.fst.comp args)
  let k := Primrec.fst.comp instr
  let i := Primrec.snd.comp instr
  let v := Primrec.snd.comp args
  let x := Primrec.list_getI.comp v (Primrec.fst.comp (Primrec.unpair.comp i))
  let y := Primrec.list_getI.comp v (Primrec.snd.comp (Primrec.unpair.comp i))
  exact Primrec.ite (Primrec.eq.comp k (Primrec.const 0)) (read_pr.comp Primrec.fst i)
    (Primrec.ite (Primrec.eq.comp k (Primrec.const 2))
      (Primrec.succ.comp (Primrec.list_getI.comp v i))
    (Primrec.ite (Primrec.eq.comp k (Primrec.const 3)) (Primrec.nat_add.comp x y)
    (Primrec.ite (Primrec.eq.comp k (Primrec.const 4)) (Primrec.nat_mul.comp x y)
      (Primrec.const 0))))

def varsOp (_ t : ℕ) (v : List (List ℕ)) :=
  let k := t.unpair.1
  let i := t.unpair.2
  if k = 0 then [i]
  else if k = 2 then v.getI i
  else if k = 3 ∨ k = 4 then v.getI i.unpair.1 ++ v.getI i.unpair.2
  else []

def termVars (t : ℕ) := course varsOp 0 t

theorem termVars_pr : Primrec termVars := by
  refine (course_pr (op := varsOp) ?_).comp (Primrec.const 0) Primrec.id
  let args := Primrec.snd (α := ℕ) (β := ℕ × List (List ℕ))
  let instr := Primrec.unpair.comp (Primrec.fst.comp args)
  let k := Primrec.fst.comp instr
  let i := Primrec.snd.comp instr
  let v := Primrec.snd.comp args
  let x := Primrec.list_getI.comp v (Primrec.fst.comp (Primrec.unpair.comp i))
  let y := Primrec.list_getI.comp v (Primrec.snd.comp (Primrec.unpair.comp i))
  exact Primrec.ite (Primrec.eq.comp k (Primrec.const 0))
    (Primrec.list_cons.comp i (Primrec.const []))
    (Primrec.ite (Primrec.eq.comp k (Primrec.const 2)) (Primrec.list_getI.comp v i)
    (Primrec.ite ((Primrec.eq.comp k (Primrec.const 3)).or (Primrec.eq.comp k (Primrec.const 4)))
      (Primrec.list_append.comp x y) (Primrec.const [])))

theorem operand_left (a b : ℕ) {k : ℕ} (h : 0 < k) :
    a < Nat.pair k (Nat.pair a b) :=
  (Nat.left_le_pair a b).trans_lt (operand _ h)

theorem operand_right (a b : ℕ) {k : ℕ} (h : 0 < k) :
    b < Nat.pair k (Nat.pair a b) :=
  (Nat.right_le_pair a b).trans_lt (operand _ h)

@[simp] theorem termVal_var (s i : ℕ) : termVal s (var i) = read s i := by
  rw [termVal, course]
  simp [var, evalOp]

@[simp] theorem termVal_zero (s : ℕ) : termVal s zero = 0 := by
  rw [termVal, course]
  simp [zero, evalOp]

@[simp] theorem termVal_succ (s a : ℕ) : termVal s (succ a) = (termVal s a).succ := by
  rw [termVal, course]
  simp [succ, evalOp, history_get, operand, termVal]

@[simp] theorem termVal_add (s a b : ℕ) : termVal s (add a b) = termVal s a + termVal s b := by
  rw [termVal, course]
  simp [add, evalOp, history_get, operand_left, operand_right, termVal]

@[simp] theorem termVal_mul (s a b : ℕ) : termVal s (mul a b) = termVal s a * termVal s b := by
  rw [termVal, course]
  simp [mul, evalOp, history_get, operand_left, operand_right, termVal]

@[simp] theorem termVars_var (i : ℕ) : termVars (var i) = [i] := by
  rw [termVars, course]
  simp [var, varsOp]

@[simp] theorem termVars_zero : termVars zero = [] := by
  rw [termVars, course]
  simp [zero, varsOp]

@[simp] theorem termVars_succ (a : ℕ) : termVars (succ a) = termVars a := by
  rw [termVars, course]
  simp [succ, varsOp, history_get, operand, termVars]

@[simp] theorem termVars_add (a b : ℕ) : termVars (add a b) = termVars a ++ termVars b := by
  rw [termVars, course]
  simp [add, varsOp, history_get, operand_left, operand_right, termVars]

@[simp] theorem termVars_mul (a b : ℕ) : termVars (mul a b) = termVars a ++ termVars b := by
  rw [termVars, course]
  simp [mul, varsOp, history_get, operand_left, operand_right, termVars]

theorem termVal_default (s i k : ℕ) (h : k ≠ 0) (u : k ≠ 2) (a : k ≠ 3) (m : k ≠ 4) :
    termVal s (Nat.pair k i) = 0 := by
  rw [termVal, course]
  simp [evalOp, h, u, a, m]

theorem termVars_default (i k : ℕ) (h : k ≠ 0) (u : k ≠ 2) (a : k ≠ 3) (m : k ≠ 4) :
    termVars (Nat.pair k i) = [] := by
  rw [termVars, course]
  simp [varsOp, h, u, a, m]

theorem term_induction {Q : ℕ → Prop} (v : ∀ i, Q (var i))
    (s : ∀ a, Q a → Q (succ a))
    (a : ∀ i j, Q i → Q j → Q (add i j))
    (m : ∀ i j, Q i → Q j → Q (mul i j))
    (z : ∀ i k, k ≠ 0 → k ≠ 2 → k ≠ 3 → k ≠ 4 → Q (Nat.pair k i))
    (n : ℕ) : Q n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨k, i, rfl⟩ : ∃ k i, n = Nat.pair k i :=
      ⟨_, _, (Nat.pair_unpair n).symm⟩
    by_cases h : k = 0
    · subst k; exact v i
    by_cases u : k = 2
    · subst k; exact s i (ih _ (operand i (by decide)))
    obtain ⟨b, c, rfl⟩ : ∃ b c, i = Nat.pair b c :=
      ⟨_, _, (Nat.pair_unpair i).symm⟩
    have left := ih b (operand_left b c (Nat.pos_of_ne_zero h))
    have right := ih c (operand_right b c (Nat.pos_of_ne_zero h))
    by_cases p : k = 3
    · subst k; exact a b c left right
    by_cases q : k = 4
    · subst k; exact m b c left right
    exact z _ k h u p q

theorem termVal_congr {s t a : ℕ} (h : ∀ i ∈ termVars a, read s i = read t i) :
    termVal s a = termVal t a := by
  induction a using term_induction with
  | v i => simpa using h i (by simp)
  | s a ih => simp only [termVal_succ, ih (by simpa using h)]
  | a b c left right | m b c left right =>
    simp only [termVal_add, termVal_mul,
      left (fun i hi => h i (by simp [hi])), right (fun i hi => h i (by simp [hi]))]
  | z i k v u a m => rw [termVal_default s i k v u a m, termVal_default t i k v u a m]

end Idempotent_Ultrafilters.Higher.Internal.SatLang
