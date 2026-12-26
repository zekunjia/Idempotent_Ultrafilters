module

public import Idempotent_Ultrafilters.LambdaPure

/-!
# Primitive defining equations for numerical symbols

The recursion rules use the paired-argument convention of Nat.Primrec.
They suffice for evaluation at numerals, without invoking the general
scheme of true universal equations. As elsewhere, function symbols here
are indexed by their denotations, not by intensional program codes.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

namespace Pure

def num : ℕ → Pure
  | 0 => .zero
  | n+1 => .succ (.num n)

def pair (p q : Pure) : Pure := .bin Primrec₂.natPair p q

def unary {f : ℕ → ℕ} (hf : Nat.Primrec f) (p : Pure) : Pure :=
  .prim (Primrec.nat_iff.mpr hf) p

def iter {f g : ℕ → ℕ} (hf : Nat.Primrec f) (hg : Nat.Primrec g) (p q : Pure) : Pure :=
  unary (hf.prec hg) (p.pair q)

@[simp] theorem val_num (x : ℕ → ℕ) (i : ℕ) : (num i).val x = i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg Nat.succ ih

theorem val_pair (x : ℕ → ℕ) (p q : Pure) :
    (p.pair q).val x = Nat.pair (p.val x) (q.val x) := rfl

theorem val_unary {f : ℕ → ℕ} (hf : Nat.Primrec f) (p : Pure) (x : ℕ → ℕ) :
    (unary hf p).val x = f (p.val x) := rfl

theorem val_iter {f g : ℕ → ℕ} (hf : Nat.Primrec f) (hg : Nat.Primrec g)
    (p q : Pure) (x : ℕ → ℕ) :
    (iter hf hg p q).val x =
      Nat.rec (motive := fun _ => ℕ) (f (p.val x))
        (fun i y => g (Nat.pair (p.val x) (Nat.pair i y))) (q.val x) := by
  rw [iter,val_unary,val_pair,Nat.unpaired,Nat.unpair_pair]

end Pure

open Idempotent_Ultrafilters.Higher.Lambda.Pure

inductive PrimEquation : Pure → Pure → Prop where
  | refl (p : Pure) : PrimEquation p p
  | symm {p q : Pure} : PrimEquation p q → PrimEquation q p
  | trans {p q r : Pure} : PrimEquation p q → PrimEquation q r → PrimEquation p r
  | succCongr {p q : Pure} : PrimEquation p q → PrimEquation p.succ q.succ
  | primCongr {f : ℕ → ℕ} (hf : Primrec f) {p q : Pure} :
      PrimEquation p q → PrimEquation (.prim hf p) (.prim hf q)
  | binCongr {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) {p q r s : Pure} :
      PrimEquation p q → PrimEquation r s → PrimEquation (.bin hf p r) (.bin hf q s)
  | zero (p : Pure) : PrimEquation (unary .zero p) .zero
  | succ (p : Pure) : PrimEquation (unary .succ p) p.succ
  | left (p q : Pure) : PrimEquation (unary .left (p.pair q)) p
  | right (p q : Pure) : PrimEquation (unary .right (p.pair q)) q
  | pairNum (m n : ℕ) : PrimEquation ((num m).pair (num n)) (num (Nat.pair m n))
  | pair {f g : ℕ → ℕ} (hf : Nat.Primrec f) (hg : Nat.Primrec g) (p : Pure) :
      PrimEquation (unary (hf.pair hg) p) ((unary hf p).pair (unary hg p))
  | comp {f g : ℕ → ℕ} (hf : Nat.Primrec f) (hg : Nat.Primrec g) (p : Pure) :
      PrimEquation (unary (hf.comp hg) p) (unary hf (unary hg p))
  | recZero {f g : ℕ → ℕ} (hf : Nat.Primrec f) (hg : Nat.Primrec g) (p : Pure) :
      PrimEquation (iter hf hg p .zero) (unary hf p)
  | recStep {f g : ℕ → ℕ} (hf : Nat.Primrec f) (hg : Nat.Primrec g) (p q : Pure) :
      PrimEquation (iter hf hg p q.succ)
        (unary hg (p.pair (q.pair (iter hf hg p q))))
  | binary {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) (p q : Pure) :
      PrimEquation (.bin hf p q) (unary (Primrec₂.unpaired'.mpr hf) (p.pair q))

namespace PrimEquation

variable {p q r s : Pure}

theorem sound (hp : PrimEquation p q) (x : ℕ → ℕ) : p.val x = q.val x := by
  induction hp with
  | refl | zero | succ | pair | comp => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | succCongr _ ih => exact congrArg Nat.succ ih
  | @primCongr f _ _ _ _ ih => exact congrArg f ih
  | @binCongr f _ _ _ _ _ _ _ ih jh => exact congrArg₂ f ih jh
  | left | right => simp only [val_unary,val_pair,Nat.unpair_pair]
  | pairNum => simp only [val_pair,val_num]
  | recZero => rw [val_iter]; rfl
  | recStep => rw [val_iter,val_unary,val_pair,val_pair,val_iter]; rfl
  | binary => rw [val_unary,val_pair,Nat.unpaired,Nat.unpair_pair]; rfl

theorem pairCongr (h : PrimEquation p q) (k : PrimEquation r s) :
    PrimEquation (p.pair r) (q.pair s) :=
  .binCongr Primrec₂.natPair h k

theorem unaryCongr {f : ℕ → ℕ} (hf : Nat.Primrec f) (h : PrimEquation p q) :
    PrimEquation (unary hf p) (unary hf q) :=
  .primCongr _ h

theorem unpairNum (n : ℕ) : PrimEquation (num n) ((num n.unpair.1).pair (num n.unpair.2)) := by
  have e := (pairNum n.unpair.1 n.unpair.2).symm
  rwa [Nat.pair_unpair] at e

theorem unaryNum {f : ℕ → ℕ} (hf : Nat.Primrec f) (n : ℕ) :
    PrimEquation (unary hf (num n)) (num (f n)) := by
  induction hf generalizing n with
  | zero => exact .zero _
  | succ => exact .succ _
  | left => exact (unaryCongr .left (unpairNum n)).trans (.left _ _)
  | right => exact (unaryCongr .right (unpairNum n)).trans (.right _ _)
  | pair hf hg ih jh =>
    exact (pair hf hg _).trans ((pairCongr (ih n) (jh n)).trans (pairNum _ _))
  | comp hf hg ih jh =>
    exact (comp hf hg _).trans ((unaryCongr hf (jh n)).trans (ih _))
  | @prec f g hf hg ih jh =>
    apply (unaryCongr (hf.prec hg) (unpairNum n)).trans
    rw [Nat.unpaired]
    generalize n.unpair = a
    obtain ⟨m,k⟩ := a
    change PrimEquation (iter hf hg (num m) (num k))
      (num (Nat.rec (motive := fun _ => ℕ) (f m)
        (fun i y => g (Nat.pair m (Nat.pair i y))) k))
    induction k with
    | zero => exact (recZero hf hg _).trans (ih m)
    | succ k hk =>
      apply (recStep hf hg (num m) (num k)).trans
      have e := (pairCongr (refl (num k)) hk).trans (pairNum _ _)
      exact (unaryCongr hg ((pairCongr (refl (num m)) e).trans (pairNum _ _))).trans (jh _)

theorem binaryNum {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) (m n : ℕ) :
    PrimEquation (.bin hf (num m) (num n)) (num (f m n)) := by
  have e := Primrec₂.unpaired'.mpr hf
  apply (binary hf _ _).trans
  apply (unaryCongr e (pairNum _ _)).trans
  simpa only [Nat.unpaired,Nat.unpair_pair] using unaryNum e (Nat.pair m n)

end PrimEquation

def Pure.subst (σ : ℕ → Pure) : Pure → Pure
  | .var i => σ i
  | .zero => .zero
  | .succ p => .succ (p.subst σ)
  | .prim hf p => .prim hf (p.subst σ)
  | .bin hf p q => .bin hf (p.subst σ) (q.subst σ)

theorem Pure.normalize (p : Pure) (x : ℕ → ℕ) :
    PrimEquation (p.subst (fun i => num (x i))) (num (p.val x)) := by
  induction p with
  | var | zero => exact .refl _
  | succ _ ih => exact .succCongr ih
  | prim hf _ ih =>
    exact (PrimEquation.primCongr hf ih).trans (.unaryNum (Primrec.nat_iff.mp hf) _)
  | bin hf _ _ ih jh =>
    exact (PrimEquation.binCongr hf ih jh).trans (.binaryNum hf _ _)

end Idempotent_Ultrafilters.Higher.Lambda
