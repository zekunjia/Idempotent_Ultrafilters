module

public import Idempotent_Ultrafilters.RelSequence
public import Idempotent_Ultrafilters.UniverseAlgebra
public import Idempotent_Ultrafilters.SelectivePlay

/-! # Rectangles with internal masks and centres -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set
open Selective (Near)
open scoped symmDiff

variable {M : Set V} {r : Mixed.Family}

theorem near_def (h : TransitiveZF M) {k : ℕ} {d x y : Env k → Set ℕ}
    (hd : RealTerm M d) (hx : RealTerm M x) (hy : RealTerm M y) :
    Definable M fun v => Near (d v) (x v) (y v) := by
  unfold Near
  apply allNat h
  have n := (first M k).num h
  exact (FilterTest.digit n hd.weaken).neg.imp
    ((FilterTest.digit n hx.weaken).iff (FilterTest.digit n hy.weaken))

theorem symm_term (h : TransitiveZF M) {k : ℕ} {x y : Env k → Set ℕ}
    (hx : RealTerm M x) (hy : RealTerm M y) :
    RealTerm M fun v => x v ∆ y v := by
  apply realAbstraction h (fun v i => i ∈ x v ∆ y v)
  have n := (first M k).num h
  have a := FilterTest.digit n hx.weaken
  have b := FilterTest.digit n hy.weaken
  exact ((a.and b.neg).or (b.and a.neg)).congr fun _ _ => mem_symmDiff.symm

structure Box (M : Set V) (r : Mixed.Family) where
  D : Set ℕ
  large : D ∈ r
  x : Set ℕ
  y : Set ℕ
  hx : x ∈ reals M
  hy : y ∈ reals M

namespace Box

def start (h : TransitiveZF M) (hr : IsUF M r) : Box M r :=
  ⟨univ,hr.univ,∅,∅,empty_real h,empty_real h⟩

def Has (Q : Box M r) (x y : Set ℕ) := Near Q.D Q.x x ∧ Near Q.D Q.y y

def Inside (Q R : Box M r) := Q.D ⊆ R.D ∧ R.Has Q.x Q.y

theorem Inside.refl (Q : Box M r) : Q.Inside Q :=
  ⟨Subset.rfl,Near.refl _ _,Near.refl _ _⟩

theorem Inside.trans {Q R S : Box M r} (h : Q.Inside R) (k : R.Inside S) :
    Q.Inside S :=
  ⟨h.1.trans k.1,k.2.1.trans (h.2.1.mono k.1),k.2.2.trans (h.2.2.mono k.1)⟩

end Box

end Idempotent_Ultrafilters.Universe.Rel
