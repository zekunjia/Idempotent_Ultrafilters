module

public import Idempotent_Ultrafilters.InternalTrees

/-!
# Coded satisfaction and simultaneous iteration

Assignments are numbers; an existential binder extends an assignment by
pairing. A reindexing term explicitly changes the assignment, so replacing
a unary predicate does not capture variables. Formula codes are prefix
lists of instruction/operand pairs. A truth set is a single coded relation
on programs and assignments, satisfying local clauses on all valid programs.

In a template, the previous predicate stands for the preceding iterate.
In the ordinary one-predicate language it is just a second spelling of the
base predicate. The switched predicate is a Boolean abbreviation: negate
the base predicate away from the zeroth column.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Internal.Truth

abbrev Rel := ℕ → Prop
abbrev Program := List (ℕ × ℕ)
abbrev Table := Program × ℕ → Prop

inductive Term where
  | arg
  | num (k : ℕ)
  | add (t u : Term)
  | mul (t u : Term)
  | pair (t u : Term)
  | left (t : Term)
  | right (t : Term)

namespace Term

def val : Term → ℕ → ℕ
  | .arg, n => n
  | .num k, _ => k
  | .add t u, n => t.val n + u.val n
  | .mul t u, n => t.val n * u.val n
  | .pair t u, n => Nat.pair (t.val n) (u.val n)
  | .left t, n => (t.val n).unpair.1
  | .right t, n => (t.val n).unpair.2

def code : Term → ℕ
  | .arg => Nat.pair 0 0
  | .num k => Nat.pair 1 k
  | .add t u => Nat.pair 2 (Nat.pair t.code u.code)
  | .mul t u => Nat.pair 3 (Nat.pair t.code u.code)
  | .pair t u => Nat.pair 4 (Nat.pair t.code u.code)
  | .left t => Nat.pair 5 t.code
  | .right t => Nat.pair 6 t.code

theorem primrec (t : Term) : Primrec t.val := by
  induction t with
  | arg => exact Primrec.id
  | num k => exact Primrec.const k
  | add t u h g => exact Primrec.nat_add.comp h g
  | mul t u h g => exact Primrec.nat_mul.comp h g
  | pair t u h g => exact Primrec.encode_iff.mpr (h.pair g)
  | left t h => exact Primrec.fst.comp (Primrec.unpair.comp h)
  | right t h => exact Primrec.snd.comp (Primrec.unpair.comp h)

end Term

inductive Expr where
  | eq (t u : Term)
  | lt (t u : Term)
  | probe (t : Term)
  | switched (t : Term)
  | prev (t : Term)
  | neg (p : Expr)
  | conj (p q : Expr)
  | ex (p : Expr)
  | atArg (t : Term) (p : Expr)

def switch (B : Rel) : Rel := fun n => if n.unpair.1 = 0 then B n else ¬ B n

theorem switch_twice (B : Rel) : switch (switch B) = B := by
  funext n
  by_cases h : n.unpair.1 = 0 <;> simp [switch, h]

namespace Expr

def code : Expr → Program
  | .eq t u => [(0,Nat.pair t.code u.code)]
  | .lt t u => [(1,Nat.pair t.code u.code)]
  | .probe t => [(2,t.code)]
  | .switched t => [(3,t.code)]
  | .prev t => [(4,t.code)]
  | .neg p => (5,0) :: p.code
  | .conj p q => (6,0) :: (p.code ++ q.code)
  | .ex p => (7,0) :: p.code
  | .atArg t p => (8,t.code) :: p.code

def eval (B Y : Rel) : Expr → Rel
  | .eq t u, n => t.val n = u.val n
  | .lt t u, n => t.val n < u.val n
  | .probe t, n => B (t.val n)
  | .switched t, n => switch B (t.val n)
  | .prev t, n => Y (t.val n)
  | .neg p, n => ¬ p.eval B Y n
  | .conj p q, n => p.eval B Y n ∧ q.eval B Y n
  | .ex p, n => ∃ i, p.eval B Y (Nat.pair n i)
  | .atArg t p, n => p.eval B Y (t.val n)

end Expr

/-- Each clause refers only to the immediate subformulas. Values on
strings that do not code formulas are immaterial. -/
structure Sat (B : Rel) (T : Table) : Prop where
  eq : ∀ t u n, T ((Expr.eq t u).code,n) ↔ t.val n = u.val n
  lt : ∀ t u n, T ((Expr.lt t u).code,n) ↔ t.val n < u.val n
  probe : ∀ t n, T ((Expr.probe t).code,n) ↔ B (t.val n)
  switched : ∀ t n, T ((Expr.switched t).code,n) ↔ switch B (t.val n)
  prev : ∀ t n, T ((Expr.prev t).code,n) ↔ B (t.val n)
  neg : ∀ p n, T ((Expr.neg p).code,n) ↔ ¬ T (p.code,n)
  conj : ∀ p q n, T ((Expr.conj p q).code,n) ↔ T (p.code,n) ∧ T (q.code,n)
  ex : ∀ p n, T ((Expr.ex p).code,n) ↔ ∃ i, T (p.code,Nat.pair n i)
  atArg : ∀ t p n, T ((Expr.atArg t p).code,n) ↔ T (p.code,t.val n)

variable {B : Rel} {T : Table} {D : Domain}

theorem Sat.sound (h : Sat B T) (p : Expr) (n : ℕ) :
    T (p.code,n) ↔ p.eval B B n := by
  induction p generalizing n with
  | eq t u => exact h.eq t u n
  | lt t u => exact h.lt t u n
  | probe t => exact h.probe t n
  | switched t => exact h.switched t n
  | prev t => exact h.prev t n
  | neg p ih => exact (h.neg p n).trans (not_congr (ih n))
  | conj p q ih jh => exact (h.conj p q n).trans (and_congr (ih n) (jh n))
  | ex p ih => exact (h.ex p n).trans (exists_congr fun _ => ih _)
  | atArg t p ih => exact (h.atArg t p n).trans (ih _)

theorem sat_of_sound (h : ∀ p : Expr, ∀ n, T (p.code,n) ↔ p.eval B B n) : Sat B T := by
  constructor <;> intros <;> simp only [h, Expr.eval]

def HasTruth (D : Domain) (B : Rel) : Prop := ∃ T, Coded D T ∧ Sat B T

def TruthSets (D : Domain) : Prop := ∀ B, Coded D B → HasTruth D B

namespace Expr

/-- Substitution always reindexes the inserted formula at the term
from the original occurrence of the previous predicate. -/
def subst : Expr → Expr → Expr
  | .prev t, q => .atArg t q
  | .neg p, q => .neg (p.subst q)
  | .conj p r, q => .conj (p.subst q) (r.subst q)
  | .ex p, q => .ex (p.subst q)
  | .atArg t p, q => .atArg t (p.subst q)
  | p, _ => p

theorem subst_eval (p q : Expr) (n : ℕ) :
    (p.subst q).eval B B n ↔ p.eval B (q.eval B B) n := by
  induction p generalizing n <;> simp_all [subst, eval]

def insert : Expr → Program → Program
  | .prev t, l => (8,t.code) :: l
  | .neg p, l => (5,0) :: p.insert l
  | .conj p r, l => (6,0) :: (p.insert l ++ r.insert l)
  | .ex p, l => (7,0) :: p.insert l
  | .atArg t p, l => (8,t.code) :: p.insert l
  | p, _ => p.code

theorem insert_code (p q : Expr) : p.insert q.code = (p.subst q).code := by
  induction p <;> simp_all [insert, subst, code]

theorem insert_primrec (p : Expr) : Primrec p.insert := by
  induction p with
  | eq t u | lt t u | probe t | switched t => exact Primrec.const _
  | prev t => exact Primrec.list_cons.comp (Primrec.const _) Primrec.id
  | neg p ih | ex p ih | atArg t p ih => exact Primrec.list_cons.comp (Primrec.const _) ih
  | conj p q ih jh =>
    exact Primrec.list_cons.comp (Primrec.const _) (Primrec.list_append.comp ih jh)

def unfoldFrom (p seed : Expr) : ℕ → Expr
  | 0 => seed
  | r+1 => p.subst (p.unfoldFrom seed r)

theorem from_primrec (p seed : Expr) : Primrec (fun r => (p.unfoldFrom seed r).code) := by
  refine (Primrec.nat_rec₁ (f := fun _ l => p.insert l) seed.code
    (p.insert_primrec.comp Primrec.snd).to₂).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [ih, insert_code, unfoldFrom]

def unfoldAt (p : Expr) : ℕ → Expr := p.unfoldFrom (.probe .arg)

theorem codes_primrec (p : Expr) : Primrec (fun r => (p.unfoldAt r).code) :=
  p.from_primrec _

end Expr

/-- A single truth set yields all finite iterates simultaneously.
No uniform selector of truth sets is required. -/
theorem iterate (H : Comprehension D) (h : HasTruth D B) (p : Expr) :
    ∃ Y : ℕ → Rel, Coded D (fun z : ℕ × ℕ => Y z.1 z.2) ∧
      (∀ n, Y 0 n ↔ B n) ∧ (∀ r n, Y (r+1) n ↔ p.eval B (Y r) n) := by
  obtain ⟨T, cT, hT⟩ := h
  let Y := fun r => (p.unfoldAt r).eval B B
  refine ⟨Y, ?_, fun _ => Iff.rfl, fun r n => p.subst_eval _ n⟩
  have g := H.map cT ((p.codes_primrec.comp Primrec.fst).pair Primrec.snd)
  exact g.of_iff fun _ => hT.sound _ _

end Idempotent_Ultrafilters.Higher.Internal.Truth
