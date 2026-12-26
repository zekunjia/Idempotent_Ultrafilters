module

public import Idempotent_Ultrafilters.Search

/-!
# Types and a recursive Henkin interpretation

Low types are finite arities of numerical functions, including arity
zero. A high type has a unique first nonnumerical argument: k numbers
precede it, its arity is n+1, and its result has an arbitrary type of
degree at most two. This normal form precludes higher-degree arguments.
The low function spaces are jointly computable, not merely pointwise
computable. High spaces are full.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

inductive Ty where
  | low (arity : ℕ)
  | high (k n : ℕ) (result : Ty)

open Ty

def arr : ℕ → Ty → Ty
  | 0, low k => low (k+1)
  | 0, high k n t => high (k+1) n t
  | n+1, t => high 0 n t

abbrev N := low 0
abbrev R := low 1
abbrev F := arr 1 N

/-- The tuple space for a positive number (n+1) of arguments. -/
def Args : ℕ → Type
  | 0 => ℕ
  | n+1 => ℕ × Args n

instance argsPrim : (n : ℕ) → Primcodable (Args n)
  | 0 => inferInstanceAs (Primcodable ℕ)
  | n+1 =>
    letI := argsPrim n
    inferInstanceAs (Primcodable (ℕ × Args n))

def Low : ℕ → Type
  | 0 => ℕ
  | n+1 => { f : Args n → ℕ // Computable f }

def arrows : ℕ → Type → Type
  | 0, α => α
  | n+1, α => ℕ → arrows n α

def Val : Ty → Type
  | low n => Low n
  | high k n t => arrows k (Low (n+1) → Val t)

def applyLow : (k : ℕ) → Low (k+1) → ℕ → Low k
  | 0, f, n => f.val n
  | k+1, f, n => ⟨fun u => f.val (n,u),
    (show Computable (f.val : ℕ × Args k → ℕ) from f.property).comp
      ((Computable.const n).pair Computable.id)⟩

def ap : (n : ℕ) → (t : Ty) → Val (arr n t) → Low n → Val t
  | 0, low k, f, x => applyLow k f x
  | 0, high _ _ _, f, x => f x
  | _+1, _, f, x => f x

theorem ext (n : ℕ) (t : Ty) (f g : Val (arr n t))
    (h : ∀ x, ap n t f x = ap n t g x) : f = g := by
  cases n with
  | succ n => exact funext h
  | zero =>
    cases t with
    | high => exact funext h
    | low k =>
      cases k with
      | zero => exact Subtype.ext (funext h)
      | succ k =>
        refine Subtype.ext (funext ?_)
        rintro ⟨i,u⟩
        exact congrArg (fun z : Low (k+1) => z.val u) (h i)

def recursor : Val (arr 0 (arr 2 R)) := fun a b =>
  ⟨Nat.rec a (fun i y => b.val (i,y)), by
    have hb : Computable (b.val : ℕ × ℕ → ℕ) := b.property
    exact Computable.nat_rec (h := fun _ z => b.val z) Computable.id
      (Computable.const a) (hb.comp Computable.snd).to₂⟩

def constFun : (r t : ℕ) → Val (arr r (arr t (low r)))
  | 0, 0 => ⟨Prod.fst, Computable.fst⟩
  | 0, _+1 => fun a _ => a
  | r+1, 0 => fun a =>
      ⟨fun z => a.val z.2,
        (show Computable (a.val : Args r → ℕ) from a.property).comp Computable.snd⟩
  | _+1, _+1 => fun a _ => a

theorem const_eq (r t : ℕ) (x : Low r) (y : Low t) :
    ap t (low r) (ap r (arr t (low r)) (constFun r t) x) y = x := by
  cases r <;> cases t <;> rfl

def distribute : (k : ℕ) → Val (arr (k+2) (arr 1 (low (k+1))))
  | 0 => fun f g => ⟨fun n => f.val (n,g.val n), by
      have hf : Computable (f.val : ℕ × ℕ → ℕ) := f.property
      exact hf.comp (Computable.id.pair g.property)⟩
  | k+1 => fun f g => ⟨fun z => f.val (z.1,g.val z.1,z.2), by
      have hf : Computable (f.val : ℕ × ℕ × Args k → ℕ) := f.property
      have hg : Computable (g.val : ℕ → ℕ) := g.property
      exact hf.comp (Computable.fst.pair ((hg.comp Computable.fst).pair Computable.snd))⟩

theorem distribute_eq (k : ℕ) (f : Low (k+2)) (g : Low 1) (n : ℕ) :
    applyLow k (ap 1 (low (k+1)) (ap (k+2) (arr 1 (low (k+1))) (distribute k) f) g) n =
      applyLow k (applyLow (k+1) f n) (applyLow 0 g n) := by
  cases k <;> rfl

end Idempotent_Ultrafilters.Higher.Fc
