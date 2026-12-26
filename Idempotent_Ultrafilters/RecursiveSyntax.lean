module

public import Idempotent_Ultrafilters.RecursiveBasis

/-!
# A parameter-free arithmetic description on the recursive reals

Atomic numerical predicates and input positions must be primitive
recursive. An environment is a finite product, extended by a new number
at each quantifier. The final environment is empty. In particular the
only varying predicate in the final formula is the input set.
-/

@[expose] public section

open Set Nat.Partrec Denumerable

namespace Idempotent_Ultrafilters.Higher

/-- A semantic presentation of first-order syntax with primitive recursive
symbols. No set parameter can occur in a numerical leaf. -/
inductive Arithmetic : {α : Type} → [Primcodable α] → (α → Set ℕ → Prop) → Prop where
  | atom {α : Type} [Primcodable α] {p : α → Prop} (hp : PrimrecPred p) :
      Arithmetic (fun a _ => p a)
  | input {α : Type} [Primcodable α] {t : α → ℕ} (ht : Primrec t) :
      Arithmetic (fun a X => t a ∈ X)
  | neg {α : Type} [Primcodable α] {p : α → Set ℕ → Prop} (hp : Arithmetic p) :
      Arithmetic (fun a X => ¬ p a X)
  | conj {α : Type} [Primcodable α] {p q : α → Set ℕ → Prop}
      (hp : Arithmetic p) (hq : Arithmetic q) : Arithmetic (fun a X => p a X ∧ q a X)
  | ex {α : Type} [Primcodable α] {p : α × ℕ → Set ℕ → Prop} (hp : Arithmetic p) :
      Arithmetic (fun a X => ∃ n, p (a,n) X)

variable {α : Type} [Primcodable α]

namespace Arithmetic

theorem of_iff {p q : α → Set ℕ → Prop} (hp : Arithmetic p)
    (h : ∀ a X, p a X ↔ q a X) : Arithmetic q :=
  (show p = q by funext a X; exact propext (h a X)) ▸ hp

theorem imp {p q : α → Set ℕ → Prop} (hp : Arithmetic p) (hq : Arithmetic q) :
    Arithmetic (fun a X => p a X → q a X) :=
  (hp.conj hq.neg).neg.of_iff fun _ _ => by simp

theorem iff' {p q : α → Set ℕ → Prop} (hp : Arithmetic p) (hq : Arithmetic q) :
    Arithmetic (fun a X => p a X ↔ q a X) :=
  ((hp.imp hq).conj (hq.imp hp)).of_iff fun _ _ => iff_iff_implies_and_implies.symm

theorem all {p : α × ℕ → Set ℕ → Prop} (hp : Arithmetic p) :
    Arithmetic (fun a X => ∀ n, p (a,n) X) :=
  hp.neg.ex.neg.of_iff fun _ _ => by simp

theorem run {e n t y : α → ℕ} (he : Primrec e) (hn : Primrec n)
    (ht : Primrec t) (hy : Primrec y) :
    Arithmetic (fun a _ => y a ∈ Code.evaln (t a) (ofNat Code (e a)) (n a)) := by
  exact atom (Primrec.eq.comp
    (Code.primrec_evaln.comp ((ht.pair ((Primrec.ofNat Code).comp he)).pair hn))
    (Primrec.option_some.comp hy))

theorem test {e n : α → ℕ} (he : Primrec e) (hn : Primrec n) :
    Arithmetic (fun a _ => n a ∈ tests (e a)) := by
  exact (all (ex (ex (run (he.comp ((Primrec.fst.comp Primrec.fst).comp Primrec.fst))
    ((Primrec.snd.comp Primrec.fst).comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
    Primrec.snd)))).conj
    (ex (run (he.comp Primrec.fst) (hn.comp Primrec.fst) Primrec.snd (Primrec.const 0)))

theorem entry {w i : α → ℕ} (hw : Primrec w) (hi : Primrec i) :
    Primrec (fun a => Basis.entry (w a) (i a)) := by
  exact Primrec.fst.comp (Primrec.unpair.comp
    (Primrec.nat_rec' (h := fun _ p => p.2.unpair.2) hi hw
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd))).to₂))

theorem cell {w s n : α → ℕ} (hw : Primrec w) (hs : Primrec s) (hn : Primrec n) :
    Arithmetic (fun a _ => n a ∈ Basis.cell tests (w a) (s a)) := by
  exact all ((atom (Primrec.nat_lt.comp Primrec.snd (hs.comp Primrec.fst))).imp
    ((test Primrec.snd (hn.comp Primrec.fst)).iff'
      (atom (Primrec.eq.comp (entry (hw.comp Primrec.fst) Primrec.snd) (Primrec.const 0)))))

theorem unbounded {w i : α → ℕ} (hw : Primrec w) (hi : Primrec i) :
    Arithmetic (fun a _ => Basis.Unbounded (Basis.cell tests (w a) (i a) ∩ tests (i a))) := by
  exact all (ex ((atom (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).conj
    ((cell (hw.comp (Primrec.fst.comp Primrec.fst))
      (hi.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).conj
      (test (hi.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))))

theorem valid {w s : α → ℕ} (hw : Primrec w) (hs : Primrec s) :
    Arithmetic (fun a _ => Basis.valid tests (w a) (s a)) := by
  exact all ((atom (Primrec.nat_lt.comp Primrec.snd (hs.comp Primrec.fst))).imp
    ((atom (Primrec.eq.comp (entry (hw.comp Primrec.fst) Primrec.snd) (Primrec.const 0))).iff'
      (unbounded (hw.comp Primrec.fst) Primrec.snd)))

theorem accepts : Arithmetic (fun _ : Unit => Basis.accepts tests) := by
  refine of_iff ?_ (fun _ X => (Basis.accepts_iff_trace tests X).symm)
  exact ex (ex ((valid Primrec.snd (Primrec.snd.comp Primrec.fst)).conj
    (all ((cell (Primrec.snd.comp Primrec.fst)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).imp (input Primrec.snd)))))

end Arithmetic

theorem recursiveUF_arithmetic :
    ∃ Φ : Set ℕ → Prop, Arithmetic (fun _ : Unit => Φ) ∧
      ∀ f : recursiveReals.Real, recursiveUF f = 0 ↔ Φ (zeros f.val) :=
  ⟨Basis.accepts tests, Arithmetic.accepts, recursiveUF_iff⟩

end Idempotent_Ultrafilters.Higher
