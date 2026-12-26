module

public import Idempotent_Ultrafilters.FcProgramSchemes
public import Idempotent_Ultrafilters.SecondStandard
public import Idempotent_Ultrafilters.SecondSentences

/-! # Numbered numerical programs in the two-sorted language

An arbitrary arity is passed as a right-nested tuple to a binary symbol.
The first argument is a guard. Off its zero slice the result is an
injective tag, chosen above the values of all prescribed binary symbols
at a common sample. The defining equations use the zero slice only.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Programs

open PRCode (Vocabulary)
open Fc.Programs (Ops Maps)

variable {A B : Type} {n m : ℕ} {V : Vocabulary}

def pack (z : A) (pair : A → A → A) : {n : ℕ} → (Fin n → A) → A
  | 0,_ => z
  | _+1,x => pair (x 0) (pack z pair (Fin.tail x))

def unpack : (n : ℕ) → ℕ → Fin n → ℕ
  | 0,_ => Fin.elim0
  | k+1,i => Fin.cons i.unpair.1 (unpack k i.unpair.2)

theorem unpack_pack (x : Fin n → ℕ) : unpack n (pack 0 Nat.pair x) = x := by
  induction n with
  | zero => exact funext fun i => nomatch i
  | succ k ih =>
    rw [pack,unpack,Nat.unpair_pair,ih]
    exact Fin.cons_self_tail x

theorem unpack_pr (n : ℕ) (i : Fin n) : Primrec (fun x => unpack n x i) := by
  induction n with
  | zero => exact nomatch i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [unpack,Fin.cons_zero]
      exact Primrec.fst.comp Primrec.unpair
    | succ j =>
      simp only [unpack,Fin.cons_succ]
      exact (ih j).comp (Primrec.snd.comp Primrec.unpair)

def reserve (l : List (PRCode 2)) := (l.map (fun p => PRCode.standard.binary p 1 0)).sum

private theorem below {b : PRCode 2} {l : List (PRCode 2)} (hb : b ∈ l) :
    PRCode.standard.binary b 1 0 ≤ reserve l := by
  induction l with
  | nil => exact (List.not_mem_nil hb).elim
  | cons x l ih =>
    rw [reserve,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hb with rfl|d
    · exact Nat.le_add_right _ _
    exact (ih d).trans (Nat.le_add_left ..)

noncomputable section

def marker (V : Vocabulary) (p : PRCode n) : ℕ :=
  reserve V.binary + 1 + Nat.pair n (Fc.Programs.tag p)

def symbol (V : Vocabulary) (p : PRCode n) (g i : ℕ) : ℕ :=
  if g = 0 then PRCode.standard.run p (unpack n i) else marker V p

theorem primitive (V : Vocabulary) (p : PRCode n) : Primrec₂ (symbol V p) := by
  have e : Primrec (fun x => PRCode.standard.run p (unpack n x)) := by
    refine (p.primitive.comp (Primrec.vector_ofFn (unpack_pr n))).of_eq ?_
    intro x
    exact congrArg p.eval (funext (List.Vector.get_ofFn _))
  exact (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const (0 : ℕ)))
    (e.comp Primrec.snd) (Primrec.const (marker V p))).to₂

theorem symbol_fresh (V : Vocabulary) (p : PRCode n) {b : PRCode 2} (hb : b ∈ V.binary) :
    symbol V p ≠ PRCode.standard.binary b := by
  intro e
  have a := congrFun (congrFun e 1) 0
  simp only [symbol,Nat.one_ne_zero,ite_false,marker] at a
  have u := below hb
  omega

theorem symbol_injective (V : Vocabulary) {p : PRCode n} {q : PRCode m}
    (e : symbol V p = symbol V q) : HEq p q := by
  have a := congrFun (congrFun e 1) 0
  simp only [symbol,Nat.one_ne_zero,ite_false,marker,Nat.add_right_inj,Nat.pair_eq_pair] at a
  obtain ⟨rfl,b⟩ := a
  exact heq_of_eq (Fc.Programs.tag_injective _ b)

def terms (V : Vocabulary) : Ops Term where
  zero := .zero
  succ := .succ
  app p x := .bin (primitive V p) .zero (pack .zero Sentence.pair x)
  unary := Term.un
  binary := Term.bin

def ops (V : Vocabulary) (S : System) : Ops S.Num where
  zero := S.zero
  succ := S.succ
  app p x := S.bin (primitive V p) S.zero (pack S.zero S.pair x)
  unary := S.un
  binary := S.bin

theorem eval_pack (S : System) (v : List S.Num) (x : Fin n → Term) :
    (pack .zero Sentence.pair x).eval S v =
      pack S.zero S.pair (fun i => (x i).eval S v) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pack,pack,Sentence.pair,Term.eval,ih]
    rfl

theorem eval_maps (V : Vocabulary) (S : System) (v : List S.Num) :
    Maps (terms V) (ops V S) (Term.eval S v) where
  zero := rfl
  succ _ := rfl
  app p x := congrArg (S.bin (primitive V p) S.zero) (eval_pack S v x)
  unary _ _ := rfl
  binary _ _ _ := rfl

theorem nat_maps (V : Vocabulary) (D : Set (Set ℕ)) :
    Maps (ops V (System.onNaturals D)) Fc.Programs.natOps id where
  zero := rfl
  succ _ := rfl
  app p x := congrArg (PRCode.standard.run p) (unpack_pack x)
  unary _ _ := rfl
  binary _ _ _ := rfl

end
end Idempotent_Ultrafilters.Higher.Second.Programs
