module

public import Idempotent_Ultrafilters.LambdaFirstOrder
public import Idempotent_Ultrafilters.LambdaWord
public import Idempotent_Ultrafilters.LambdaFree
public import Idempotent_Ultrafilters.InternalTrees

/-!
# First-order evaluation of labelled trees at any fixed height

Addresses are obtained from zero by pairing the current address with
the next child index and adding one. The label at a leaf is a finite
list of string codes, and the same label function is read at all
positions. Unrolling the height introduces numerical quantifiers only.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

namespace FixedTree

def child (t i : ℕ) := Nat.pair t i + 1

theorem child_pr : Primrec₂ child := Primrec.succ.comp₂ Primrec₂.natPair

def strings (n : ℕ) := Denumerable.ofNat (List ℕ) n

def size (n : ℕ) := (strings n).length

def entry (n j : ℕ) := (strings n).getI j

theorem strings_pr : Primrec strings := Primrec.ofNat (List ℕ)

theorem size_pr : Primrec size := Primrec.list_length.comp strings_pr

theorem entry_pr : Primrec₂ entry :=
  (Primrec.list_getI.comp (strings_pr.comp Primrec.fst) Primrec.snd).to₂

def matchesWord (x : ℕ → ℕ) (s : ℕ) := ∀ i < Word.length s, x i = Word.bit s i

def matchesLeaf (x : ℕ → ℕ) (n : ℕ) := ∃ j < size n, matchesWord x (entry n j)

def evaluate : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ → Prop
  | 0, c, x, t => matchesLeaf x (c t)
  | k+1, c, x, t =>
    Internal.FiniteTree.node (c t) (fun i => evaluate k c x (child t i))

variable {Γ : Ctx}

def wordAt (x : Var Γ R) (s : Term Γ N) : Form Γ :=
  .all N (.imp (greater (.app (.prim Word.length_pr) s.wk) (.var .zero))
    (.eq (.app (.var x.succ) (.var .zero)) (.app (.app (.bin Word.bit_pr) s.wk) (.var .zero))))

def leafAt (x : Var Γ R) (l : Term Γ N) : Form Γ :=
  .ex N (.and (greater (.app (.prim size_pr) l.wk) (.var .zero))
    (wordAt x.succ (.app (.app (.bin entry_pr) l.wk) (.var .zero))))

def nextAt (t : Term Γ N) : Term (N :: Γ) N :=
  .app (.app (.bin child_pr) t.wk) (.var .zero)

theorem wordAt_arithmetic (x : Var Γ R) {s : Term Γ N} (hs : ArTerm s) :
    Arithmetic (wordAt x s) :=
  .all (.imp (.imp (.eq (.bin _ (.prim _ hs.wk) (.var _)) .zero) .bot)
    (.eq (.read _ (.var _)) (.bin _ hs.wk (.var _))))

theorem leafAt_arithmetic (x : Var Γ R) {l : Term Γ N} (hl : ArTerm l) :
    Arithmetic (leafAt x l) :=
  .ex (.and (.imp (.eq (.bin _ (.prim _ hl.wk) (.var _)) .zero) .bot)
    (wordAt_arithmetic _ (.bin _ hl.wk (.var _))))

theorem nextAt_arithmetic {t : Term Γ N} (ht : ArTerm t) : ArTerm (nextAt t) :=
  .bin _ ht.wk (.var _)

theorem wordAt_iff (x : Var Γ R) (s : Term Γ N) (γ : ctx Γ) :
    (wordAt x s).holds γ ↔ matchesWord (x.interp γ) (s.interp γ) := by
  unfold matchesWord
  rw [wordAt,Form.holds]
  apply forall_congr'
  intro i
  refine (imp_congr (greater_iff (.app (.prim Word.length_pr) s.wk) (.var .zero) (γ,i))
    Iff.rfl).trans ?_
  have e := s.interp_wk (τ := N) γ i
  change (Nat.lt i (Word.length ((s.wk (τ := N)).interp (γ,i))) →
    x.interp γ i = Word.bit ((s.wk (τ := N)).interp (γ,i)) i) ↔ _
  rw [e]
  exact Iff.rfl

theorem leafAt_iff (x : Var Γ R) (l : Term Γ N) (γ : ctx Γ) :
    (leafAt x l).holds γ ↔ matchesLeaf (x.interp γ) (l.interp γ) := by
  unfold matchesLeaf
  rw [leafAt,Form.holds]
  apply exists_congr
  intro j
  refine (and_congr (greater_iff (.app (.prim size_pr) l.wk) (.var .zero) (γ,j))
    (wordAt_iff x.succ (.app (.app (.bin entry_pr) l.wk) (.var .zero)) (γ,j))).trans ?_
  have e := l.interp_wk (τ := N) γ j
  change (Nat.lt j (size ((l.wk (τ := N)).interp (γ,j))) ∧
    matchesWord (x.interp γ) (entry ((l.wk (τ := N)).interp (γ,j)) j)) ↔ _
  rw [e]
  exact Iff.rfl

theorem nextAt_interp (t : Term Γ N) (γ : ctx Γ) (i : ℕ) :
    (nextAt t).interp (γ,i) = child (t.interp γ) i :=
  congrArg (fun n => child n i) (t.interp_wk (τ := N) γ i)

end FixedTree

open FixedTree

def evalAt : {Γ : Ctx} → ℕ → Var Γ R → Var Γ R → Term Γ N → Form Γ
  | _, 0, c, x, t => leafAt x (.app (.var c) t)
  | _, k+1, c, x, t =>
    let z := Form.eq (.app (.var c) t) .zero
    let p := evalAt k c.succ x.succ (nextAt t)
    (z.and (.ex N p)).or (z.neg.and (.all N p))

variable {Γ : Ctx}

theorem evalAt_arithmetic (k : ℕ) (c x : Var Γ R) {t : Term Γ N} (ht : ArTerm t) :
    Arithmetic (evalAt k c x t) := by
  induction k generalizing Γ with
  | zero => exact leafAt_arithmetic _ (.read _ ht)
  | succ k ih =>
    have z : Arithmetic (Form.eq (.app (.var c) t) .zero) := .eq (.read c ht) .zero
    have p := ih c.succ x.succ (nextAt_arithmetic ht)
    exact .imp (.imp (.and z (.ex p)) .bot) (.and (.imp z .bot) (.all p))

theorem evalAt_iff (k : ℕ) (c x : Var Γ R) (t : Term Γ N) (γ : ctx Γ) :
    (evalAt k c x t).holds γ ↔ evaluate k (c.interp γ) (x.interp γ) (t.interp γ) := by
  induction k generalizing Γ with
  | zero => exact leafAt_iff x (.app (.var c) t) γ
  | succ k ih =>
    have step (i : ℕ) :
        (evalAt k c.succ x.succ (nextAt t)).holds (γ,i) ↔
        evaluate k (c.interp γ) (x.interp γ) (child (t.interp γ) i) := by
      exact (ih c.succ x.succ (nextAt t) (γ,i)).trans
        (iff_of_eq (congrArg (evaluate k (c.interp γ) (x.interp γ)) (nextAt_interp t γ i)))
    rw [evalAt,Form.holds_or]
    exact or_congr (and_congr Iff.rfl (exists_congr step))
      (and_congr Iff.rfl (forall_congr' step))

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
