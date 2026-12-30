module

public import Idempotent_Ultrafilters.WeakBetaAlgebra
public import Idempotent_Ultrafilters.LambdaIteration

/-! # Arithmetic induction for congruences -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

variable {C : Frame false} (d : Weak C)

def Cong (m a b : C.Num) := @Balance C.Num d.arith.algebra m a b

def modulus (b i : C.Num) := d.M.plus (d.M.times (d.M.succ i) b) d.M.one

theorem induction {P : C.Num → Prop} (t : Numeric C [N] fun e => P e.2)
    (z : P d.M.zero) (s : ∀ i, P i → P (d.M.succ i)) : ∀ i, P i := by
  rw [← d.implements.zero] at z
  rw [← d.implements.succ] at s
  exact t.induct z s

variable {Γ : Ctx} {f g m : Args C Γ → C.Num}

theorem add (x : Poly C Γ f) (y : Poly C Γ g) :
    Poly C Γ fun e => d.M.plus (f e) (g e) := by
  rw [← d.implements.as_add d.core]
  exact x.binary Primrec.nat_add y

theorem mul (x : Poly C Γ f) (y : Poly C Γ g) :
    Poly C Γ fun e => d.M.times (f e) (g e) := by
  rw [← d.implements.as_mul d.core]
  exact x.binary Primrec.nat_mul y

theorem next (x : Poly C Γ f) : Poly C Γ fun e => d.M.succ (f e) := by
  rw [← d.implements.succ]
  exact x.succ

theorem le (x : Poly C Γ f) (y : Poly C Γ g) :
    Numeric C Γ fun e => d.M.Le (f e) (g e) := by
  unfold PRCode.Model.Le
  rw [← d.implements.as_sub d.core, ← d.implements.zero]
  exact x.le y

theorem lt (x : Poly C Γ f) (y : Poly C Γ g) :
    Numeric C Γ fun e => d.M.Lt (f e) (g e) :=
  (d.le y x).neg

theorem poly_modulus (x : Poly C Γ f) (y : Poly C Γ g) :
    Poly C Γ fun e => d.modulus (f e) (g e) :=
  d.add (d.mul (d.next y) x) (.const _)

theorem numeric_cong (a : Poly C Γ m) (x : Poly C Γ f) (y : Poly C Γ g) :
    Numeric C Γ fun e => d.Cong (m e) (f e) (g e) := by
  change Numeric C Γ fun e => ∃ u v,
    d.M.plus (f e) (d.M.times (m e) u) = d.M.plus (g e) (d.M.times (m e) v)
  apply Numeric.ex d.projects
  apply Numeric.ex d.projects
  exact Numeric.eq (d.add x.wk.wk (d.mul a.wk.wk Poly.last.wk))
    (d.add y.wk.wk (d.mul a.wk.wk Poly.last))

theorem read {k : C.Num → C.Num} (cap : C.Realizes k) (x : Poly C Γ f) :
    Poly C Γ fun e => k (f e) := by
  obtain ⟨a,h⟩ := cap
  exact (Poly.read a x).congr fun _ => h _

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
