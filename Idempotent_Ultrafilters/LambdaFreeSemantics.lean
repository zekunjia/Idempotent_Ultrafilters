module

public import Idempotent_Ultrafilters.LambdaType
public import Idempotent_Ultrafilters.ArithFunctional

/-! # Transporting the free-ultrafilter clauses to simple types -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

open Arith

def barMap (x : R.den) : R.den := realEquiv.symm (arithmetic.bar (realEquiv x))

def signMap (x : R.den) : R.den := realEquiv.symm (arithmetic.sign (realEquiv x))

def capMap (x y : R.den) : R.den :=
  realEquiv.symm (arithmetic.cap (realEquiv x) (realEquiv y))

def FreeMap (u : F.den) :=
  (∀ x : R.den, u x = 0 ∨ u (barMap x) = 0) ∧
  (∀ x y : R.den, u (capMap x y) = 0 → u y = 0) ∧
  (∀ x y : R.den, u x = 0 → u y = 0 → u (capMap x y) = 0) ∧
  (∀ x : R.den, u x = 0 → ∀ n : ℕ, ∃ i > n, x i = 0) ∧
  ∀ x : R.den, u x = u (signMap x)

theorem freeMap_iff (u : F.den) :
    FreeMap u ↔ arithmetic.FreeUF (asFunctional u) := by
  constructor
  · rintro ⟨he,hu,hi,hb,hn⟩
    exact ⟨fun x => he (realEquiv.symm x),
      fun x y => hu (realEquiv.symm x) (realEquiv.symm y),
      fun x y => hi (realEquiv.symm x) (realEquiv.symm y),
      fun x => hb (realEquiv.symm x),fun x => hn (realEquiv.symm x)⟩
  · intro h
    exact ⟨fun x => h.either (realEquiv x),
      fun x y => h.upward (realEquiv x) (realEquiv y),
      fun x y => h.inter (realEquiv x) (realEquiv y),
      fun x => h.unbounded (realEquiv x),fun x => h.normalize (realEquiv x)⟩

end Idempotent_Ultrafilters.Higher.Lambda
