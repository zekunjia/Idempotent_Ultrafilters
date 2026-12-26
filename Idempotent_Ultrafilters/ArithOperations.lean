module

public import Idempotent_Ultrafilters.ArithSpace
public import Idempotent_Ultrafilters.ArithRec

/-! # Ground recursion with arbitrary finite-type parameters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Arith

open Encodable

def Map.prim {f : ℕ → ℕ} (hf : Primrec f) : Map num num :=
  ⟨f, fun h => (Fn.prim hf).comp h⟩

theorem arith_binary {F : ℕ → Map num (arrow num num)}
    (hf : (arrow num (arrow num num)).good F) :
    Fn fun t : ℕ × ℕ × ℕ => F t.1 t.2.1 t.2.2 := by
  have h1 : Fn (fun i : ℕ => i.unpair.1) := Fn.prim (Primrec.fst.comp Primrec.unpair)
  have h2 : Fn (fun i : ℕ => i.unpair.2.unpair.1) :=
    Fn.prim (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  have h3 : Fn (fun i : ℕ => i.unpair.2.unpair.2) :=
    Fn.prim (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  have hz : Fn fun i : ℕ => F i.unpair.1 i.unpair.2.unpair.1 i.unpair.2.unpair.2 :=
    @hf _ h1 (fun i => i.unpair.2.unpair.1) h2 id (Fn.prim Primrec.id)
      (fun i => i.unpair.2.unpair.2) h3
  have h := hz.pre (d := fun p : ℕ × ℕ × ℕ => Nat.pair p.1 (Nat.pair p.2.1 p.2.2))
    (Primrec₂.natPair.comp Primrec.fst
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
  simpa only [Nat.unpair_pair] using h

def Map.recursion {X : Space} (a : Map X num) (f : Map X (arrow num (arrow num num)))
    (n : Map X num) : Map X num where
  act x := Nat.rec (motive := fun _ => ℕ) (a x) (fun i k => f x i k) (n x)
  preserves {x} hx := by
    have hg := Fn.recursion (f := fun m i k => f (x m) i k)
      (a.preserves hx) (arith_binary (f.preserves hx))
    exact hg.comp ((Fn.prim Primrec.id).pair (n.preserves hx))

def Map.binary {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) : Map num (arrow num num) :=
  Map.curry (X := num) (Y := num) (Z := num)
    ⟨fun t => f t.1 t.2,fun {_} h => (Fn.prim hf).comp (Fn.pair h.1 h.2)⟩

end Idempotent_Ultrafilters.Higher.Arith
