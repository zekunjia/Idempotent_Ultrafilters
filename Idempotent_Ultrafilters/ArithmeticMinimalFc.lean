module

public import Idempotent_Ultrafilters.FcCoreSignal
public import Idempotent_Ultrafilters.FcFusion

/-!
# Numerical-observation certificates for the degree-two calculus

A certificate has no extensionality, existential induction, universal
arithmetic identities, or choice constructor. It can observe a defining
equation of a functional expression only after applying it to enough
arguments to obtain a number. Congruence transports numerical equalities
through terms, not equalities of functions through formulas.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Minimal

open Ty Term Search

inductive Trace : {Γ : Ctx} → List (Form Γ) → Form Γ → Prop where
  | hyp {Γ H} {p : Form Γ} : p ∈ H → Trace H p
  | add {Γ H} {p q : Form Γ} : Trace H p → Trace (q::H) p
  | intro {Γ H} {p q : Form Γ} : Trace (p::H) q → Trace H (.imp p q)
  | mp {Γ H} {p q : Form Γ} : Trace H (.imp p q) → Trace H p → Trace H q
  | classical {Γ H} {p : Form Γ} : Trace (p.neg::H) .bot → Trace H p
  | conj {Γ H} {p q : Form Γ} : Trace H p → Trace H q → Trace H (.and p q)
  | left {Γ H} {p q : Form Γ} : Trace H (.and p q) → Trace H p
  | right {Γ H} {p q : Form Γ} : Trace H (.and p q) → Trace H q
  | gen {Γ H t} {p : Form (t::Γ)} : Trace (up H t) p → Trace H (.all t p)
  | spec {Γ H t} {p : Form (t::Γ)} (x : Term Γ t) : Trace H (.all t p) → Trace H (p.inst x)
  | witness {Γ H t} {p : Form (t::Γ)} (x : Term Γ t) : Trace H (p.inst x) → Trace H (.ex t p)
  | obtain {Γ H t} {q : Form Γ} {p : Form (t::Γ)} :
      Trace H (.ex t p) → Trace (p::up H t) q.wk → Trace H q
  | refl {Γ H} (x : Term Γ N) : Trace H (.eq x x)
  | sym {Γ H} {x y : Term Γ N} : Trace H (.eq x y) → Trace H (.eq y x)
  | trans {Γ H} {x y z : Term Γ N} : Trace H (.eq x y) → Trace H (.eq y z) → Trace H (.eq x z)
  | congr {Γ H} {x y : Term Γ N} (d : Trace H (.eq x y)) (b : Term (N::Γ) N) :
      Trace H (.eq (b.subst (plug x)) (b.subst (plug y)))
  | eqn {Γ H} {x y : Term Γ N} : Equation Γ x y .elementary → Trace H (.eq x y)
  | atOne {Γ H} {x y : Term Γ R} (d : Equation Γ x y .elementary) (i : Term Γ N) :
      Trace H (.eq (x.atNum i) (y.atNum i))
  | atTwo {Γ H} {x y : Term Γ (low 2)} (d : Equation Γ x y .elementary) (i j : Term Γ N) :
      Trace H (.eq (x.two i j) (y.two i j))
  | nz {Γ H} : Trace (Γ := Γ) H (isZero zero.succ).neg
  | induct {Γ H} (p : Form (N::Γ)) (a : QF p) :
      Trace H (p.inst zero) → Trace (p::up H N) (p.subst advance) → Trace H (.all N p)

variable {Γ : Ctx} {H : List (Form Γ)} {p q : Form Γ}

theorem Trace.basic (d : Trace H p) : BasicProof H p := by
  induction d with
  | hyp h => exact .hyp h
  | add _ i => exact i.add
  | intro _ i => exact .intro i
  | mp _ _ i j => exact .mp i j
  | classical _ i => exact .classical i
  | conj _ _ i j => exact .conj i j
  | left _ i => exact .left i
  | right _ i => exact .right i
  | gen _ i => exact .gen i
  | spec x _ i => exact .spec x i
  | witness x _ i => exact .witness x i
  | obtain _ _ i j => exact .obtain i j
  | refl x => exact .refl x
  | sym _ i => exact i.sym
  | trans _ _ i j => exact i.trans j
  | @congr Γ H x y _ b i =>
    let a := b.subst (plug x)
    have t := Proof.replace (.eq a.wk b) i
    change BasicProof H (.eq (a.wk.subst (plug x)) a) →
      BasicProof H (.eq (a.wk.subst (plug y)) (b.subst (plug y))) at t
    rw [Term.drop_wk,Term.drop_wk] at t
    exact t (.refl _)
  | eqn e => exact .defining e
  | atOne e i => exact (Proof.defining e).fn (n := 0) (t := N) i
  | atTwo e i j => exact ((Proof.defining e).fn (n := 0) (t := R) i).fn (n := 0) (t := N) j
  | nz => exact .nonzero _
  | induct p h _ _ i j => exact .induction p (.inr (.matrix h)) i j

theorem top : Trace (p::H) p := .hyp (List.mem_cons_self ..)

theorem Trace.absurd (d : Trace H .bot) : Trace H p := .classical d.add

theorem Trace.input {x y : Term Γ N} (d : Trace H (.eq x y)) (f : Term Γ R) :
    Trace H (.eq (f.atNum x) (f.atNum y)) := by
  have s : Trace H (.eq ((f.wk.subst (plug x)).atNum x) ((f.wk.subst (plug y)).atNum y)) :=
    d.congr (f.wk.atNum (.var .here))
  rwa [Term.drop_wk,Term.drop_wk] at s

theorem one_nz : Trace H (isZero one).neg :=
  .intro (.mp .nz ((Trace.eqn (.numeral 0)).trans top))

end Idempotent_Ultrafilters.Higher.Fc.Minimal
