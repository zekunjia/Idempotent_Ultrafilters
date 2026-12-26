module

public import Idempotent_Ultrafilters.LambdaCoreSignal
public import Idempotent_Ultrafilters.LambdaLowObserve

/-!
# Rule budgets for extracting search

These interfaces are parametric in an arbitrary propositional and
quantifier calculus. In particular there is no extensionality principle,
no rule of replacement for type-one or type-two equality, and no
equations for indexed arithmetic symbols. The choice instance is
deliberately separate from the induction argument.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Minimal

open Henkin Search Term

/-- The only reductions required are the two recursor equations,
beta at a numerical argument and erasing a numerical argument by K. -/
inductive Step (Γ : Ctx) : {σ : Ty} → Term Γ σ → Term Γ σ → Prop where
  | recZero (a : Term Γ N) (f : Term Γ (N ⇒ₜ R)) :
      Step Γ (.recursor a f .zero) a
  | recStep (a : Term Γ N) (f : Term Γ (N ⇒ₜ R)) (i : Term Γ N) :
      Step Γ (.recursor a f i.succ) ((f.app i).app (.recursor a f i))
  | beta {σ} (b : Term (N::Γ) σ) (x : Term Γ N) : Step Γ (b.lam.app x) (b.inst x)
  | K {σ} (b : Term Γ σ) (i : Term Γ N) : Step Γ (((Term.K σ N).app b).app i) b

theorem Step.eqn {Γ : Ctx} {σ} {x y : Term Γ σ} (h : Step Γ x y) :
    Equation Γ x y .recursion := by
  cases h with
  | recZero => exact .recZero ..
  | recStep => exact .recStep ..
  | beta => exact .beta ..
  | K => exact .K ..

/-- Arithmetic resources used in the detection proof. Defining equations
are observed only at number type, directly or at one numerical argument. -/
structure Resources (L : Logic) : Prop where
  num : L.allow N
  real : L.allow R
  fn : L.allow F
  refl : ∀ {Γ H} (x : Term Γ N), L.derives H (.eq x x)
  sym : ∀ {Γ H} {x y : Term Γ N}, L.derives H (.eq x y) → L.derives H (.eq y x)
  trans : ∀ {Γ H} {x y z : Term Γ N},
    L.derives H (.eq x y) → L.derives H (.eq y z) → L.derives H (.eq x z)
  congr : ∀ {Γ H} {x y : Term Γ N}, L.derives H (.eq x y) →
    ∀ b : Term (N::Γ) N, L.derives H (.eq (b.inst x) (b.inst y))
  equation : ∀ {Γ H} {x y : Term Γ N}, Step Γ x y → L.derives H (.eq x y)
  atNum : ∀ {Γ H} {x y : Term Γ R}, Step Γ x y →
    ∀ b : Term Γ N, L.derives H (.eq (x.app b) (y.app b))
  nonzero : ∀ {Γ H}, L.derives (Γ := Γ) H (isZero one).neg
  induct : ∀ {Γ H} (p : Form (N::Γ)), QF p → L.derives H (p.inst .zero) →
    L.derives (p::up H N) (p.subst advance) → L.derives H (.all N p)

/-- The small-sort calculus realizes the interface by using replacement
at type zero only. -/
theorem low_resources : Resources (Low.logic .recursion) where
  num := .inl rfl
  real := .inr (.inl rfl)
  fn := .inr (.inr rfl)
  refl := Low.Derive.refl
  sym := Low.Derive.sym
  trans := Low.Derive.trans
  congr e b := Low.Observe.of_small (.inl rfl) e b
  equation e := (Low.Observe.of_equation e.eqn).test
  atNum e b := ((Low.Observe.of_equation e.eqn).fn b).test
  nonzero := Low.Derive.nonzero .zero
  induct := Low.Derive.induction

namespace Resources

variable {L : Logic} (k : Resources L) {Γ : Ctx} {H : List (Form Γ)}

include k

theorem arg {x y : Term Γ N} (e : L.derives H (.eq x y)) (f : Term Γ R) :
    L.derives H (.eq (f.app x) (f.app y)) := by
  have d : L.derives H (.eq ((f.wk.inst x).app x) ((f.wk.inst y).app y)) :=
    k.congr e (f.wk.app (.var .zero))
  rwa [drop_wk,drop_wk] at d

theorem gate (x y : Term Γ N) :
    L.derives H (.eq ((signal.app x).app y) (recursor zero (hold y) x)) := by
  let b : Term (N::Γ) N := .recursor .zero (hold (.var .zero)) x.wk
  have e : L.derives H (.eq ((signal.app x).app y) (b.lam.app y)) :=
    k.atNum (.beta (.lam (.recursor .zero (hold (.var .zero)) (.var (.succ .zero)))) x) y
  have z : L.derives H (.eq (b.lam.app y) (recursor zero (hold y) (x.wk.inst y))) :=
    k.equation (.beta b y)
  rw [drop_wk] at z
  exact k.trans e z

theorem hit {x : Term Γ N} (e : L.derives H (isZero x)) (y : Term Γ N) :
    L.derives H (isZero ((signal.app x).app y)) := by
  have z : L.derives H (.eq (recursor zero (hold (y.wk.inst x)) x)
      (recursor zero (hold (y.wk.inst zero)) zero)) :=
    k.congr e (.recursor .zero (hold y.wk) (.var .zero))
  rw [drop_wk,drop_wk] at z
  exact k.trans (k.gate x y) (k.trans z (k.equation (.recZero _ _)))

theorem miss {x : Term Γ N} (e : L.derives H (isZero x).neg) (y : Term Γ N) :
    L.derives H (.eq ((signal.app x).app y) y) := by
  let i : Term (N::Γ) N := .var .zero
  let p : Form (N::Γ) := .imp (isZero i).neg (.eq ((signal.app i).app y.wk) y.wk)
  have ind : L.derives H (.all N p) := by
    apply k.induct p (.imp (.imp (.eq ..) .bot) (.eq ..))
    · exact L.intro (L.explode (L.mp L.first (k.refl _)))
    apply L.intro
    let a := y.wk.subst advance
    let b := recursor zero (hold a) i
    exact k.trans (k.gate i.succ a) (k.trans (k.equation (.recStep _ _ _))
      (k.trans (k.atNum (.K ((K N N).app a) i) b) (k.equation (.K a b))))
  have r : L.derives H (.imp (isZero x).neg
      (.eq ((signal.app x).app (y.wk.inst x)) (y.wk.inst x))) := L.spec k.num x ind
  rw [drop_wk] at r
  exact L.mp r e

theorem scan_at (f : Term Γ R) (j : Term Γ N) :
    L.derives H (.eq ((scan f).app j) (value f j)) := by
  have z : L.derives H (.eq ((scan f).app j) (.recursor one ((update f).wk.inst j) j)) :=
    k.equation (.beta (.recursor one (update f).wk (.var .zero)) j)
  rwa [drop_wk] at z

theorem advance_scan (f : Term Γ R) (i : Term Γ N) :
    L.derives H (.eq ((scan f).app i.succ)
      ((signal.app (f.app i)).app ((scan f).app i))) := by
  have v : L.derives H (.eq (((update f).app i).app (value f i))
      ((signal.app ((f.wk.inst i).app i)).app (value f i))) :=
    k.atNum (.beta (.app signal (.app f.wk (.var .zero))) i) _
  rw [drop_wk] at v
  exact k.trans (k.scan_at f i.succ) (k.trans (k.equation (.recStep ..))
    (k.trans v (k.arg (k.sym (k.scan_at f i)) _)))

end Resources

end Idempotent_Ultrafilters.Higher.Lambda.Minimal
