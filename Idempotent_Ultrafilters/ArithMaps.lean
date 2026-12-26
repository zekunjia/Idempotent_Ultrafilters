module

public import Idempotent_Ultrafilters.ArithBase

/-! # Arithmetic graphs and changes of variables -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Arith

open Encodable

variable {α β γ δ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ]

variable {f : α → β} {g : β → γ} {p : β → Prop}

theorem Fn.prim (h : Primrec f) : Fn f :=
  A.prim (Primrec.eq.comp (h.comp Primrec.fst) Primrec.snd)

theorem A.comp (hp : A p) (hf : Fn f) : A fun x => p (f x) := by
  have d : A fun x => ∃ y, f x = y ∧ p y :=
    A.ex (P := fun x y => f x = y ∧ p y) (A.conj hf (hp.pre Primrec.snd))
  exact d.congr fun _ => by simp

theorem Fn.pair {s : α → γ} (hf : Fn f) (hs : Fn s) :
    Fn fun x => (f x,s x) := by
  have hr := A.conj (A.pre hf (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
    (A.pre hs (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))
  exact hr.congr fun t => Prod.ext_iff

theorem Fn.pre {d : γ → α} (hf : Fn f) (hd : Primrec d) : Fn fun x => f (d x) :=
  A.pre hf ((hd.comp Primrec.fst).pair Primrec.snd)

theorem Fn.comp (hg : Fn g) (hf : Fn f) : Fn (g ∘ f) :=
  A.comp hg ((hf.pre Primrec.fst).pair (Fn.prim Primrec.snd))

theorem A.equal {g : α → β} (hf : Fn f) (hg : Fn g) : A fun x => f x = g x :=
  A.comp hf ((Fn.prim Primrec.id).pair hg)

theorem Fn.test {p : α → Prop} [DecidablePred p] (h : A p) :
    Fn fun x => if p x then (0 : ℕ) else 1 := by
  have d : A fun t : α × ℕ => (p t.1 ∧ 0 = t.2) ∨ (¬ p t.1 ∧ 1 = t.2) :=
    ((h.pre Primrec.fst).conj (A.prim (Primrec.eq.comp (Primrec.const 0) Primrec.snd))).disj
      ((h.neg.pre Primrec.fst).conj (A.prim (Primrec.eq.comp (Primrec.const 1) Primrec.snd)))
  exact d.congr fun t => by by_cases e : p t.1 <;> simp [e]

end Idempotent_Ultrafilters.Higher.Arith
