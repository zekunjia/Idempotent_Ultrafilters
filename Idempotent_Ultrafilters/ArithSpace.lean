module

public import Idempotent_Ultrafilters.ArithMaps

/-! # Finite-type spaces of arithmetic families -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Arith

open Encodable

/-- A family of elements of a type can depend on a numerical index.
Allowed dependence is stable under arithmetic changes of index. -/
structure Space where
  carrier : Type
  good : (ℕ → carrier) → Prop
  const : ∀ a, good (fun _ => a)
  reindex : ∀ {x : ℕ → carrier}, good x → ∀ {f : ℕ → ℕ}, Fn f → good (x ∘ f)

instance : CoeSort Space Type := ⟨Space.carrier⟩

abbrev num : Space where
  carrier := ℕ
  good := Fn
  const a := Fn.prim (Primrec.const a)
  reindex hx := fun {_} hf => hx.comp hf

variable {X Y Z : Space}

structure Map (X Y : Space) where
  act : X → Y
  preserves : ∀ {x : ℕ → X}, X.good x → Y.good (act ∘ x)

instance : CoeFun (Map X Y) (fun _ => X → Y) := ⟨Map.act⟩

@[ext] theorem Map.ext {f g : Map X Y} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g
  congr
  exact funext h

def arrow (X Y : Space) : Space where
  carrier := Map X Y
  good F := ∀ {σ : ℕ → ℕ}, Fn σ → ∀ {x : ℕ → X}, X.good x →
    Y.good (fun i => F (σ i) (x i))
  const f := fun {_} _ {_} hx => f.preserves hx
  reindex hF := fun {_} hf {_} hg {_} hx => hF (hf.comp hg) hx

def prod (X Y : Space) : Space where
  carrier := X × Y
  good x := X.good (fun i => (x i).1) ∧ Y.good (fun i => (x i).2)
  const x := ⟨X.const x.1,Y.const x.2⟩
  reindex hx := fun {_} hf => ⟨X.reindex hx.1 hf,Y.reindex hx.2 hf⟩

def unit : Space where
  carrier := Unit
  good _ := True
  const _ := trivial
  reindex _ := fun {_} _ => trivial

instance : CoeFun (arrow X Y).carrier (fun _ => X → Y) := ⟨Map.act⟩

def Map.id (X : Space) : Map X X := ⟨_root_.id,fun h => h⟩

def Map.const (X : Space) (y : Y) : Map X Y := ⟨fun _ => y,fun _ => Y.const y⟩

def Map.comp (g : Map Y Z) (f : Map X Y) : Map X Z :=
  ⟨fun x => g (f x),fun h => g.preserves (f.preserves h)⟩

def Map.pair (f : Map X Y) (g : Map X Z) : Map X (prod Y Z) :=
  ⟨fun x => (f x,g x),fun h => ⟨f.preserves h,g.preserves h⟩⟩

def Map.fst (X Y : Space) : Map (prod X Y) X := ⟨Prod.fst,fun h => h.1⟩
def Map.snd (X Y : Space) : Map (prod X Y) Y := ⟨Prod.snd,fun h => h.2⟩

def Map.app (f : Map X (arrow Y Z)) (g : Map X Y) : Map X Z :=
  ⟨fun x => f x (g x),fun h => f.preserves h (Fn.prim Primrec.id) (g.preserves h)⟩

def Map.curry (f : Map (prod X Y) Z) : Map X (arrow Y Z) where
  act x := (⟨fun y => f (x,y),fun {y} hy =>
    f.preserves (x := fun i => (x,y i)) ⟨X.const x,hy⟩⟩ : Map Y Z)
  preserves {x} hx {σ} hf {y} hy :=
    f.preserves (x := fun i => (x (σ i),y i)) ⟨X.reindex hx hf,hy⟩

end Idempotent_Ultrafilters.Higher.Arith
