module

public import Idempotent_Ultrafilters.SearchBudgetSyntax

/-! # Choice-free derivations using only numerical equations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Budget

open Expr

/-- These are the entire computation interface. In particular, the last
three equations describe observations at individual numerical arguments,
not equations between functions. -/
inductive Compute {Γ : Ctx} : Expr Γ N → Expr Γ N → Prop
  | addZero (x : Expr Γ N) : Compute (add x zero) x
  | addStep (x y : Expr Γ N) : Compute (add x y.succ) (add x y).succ
  | lowerZero : Compute (lower zero) zero
  | lowerStep (x : Expr Γ N) : Compute (lower x.succ) x
  | subZero (x : Expr Γ N) : Compute (sub x zero) x
  | subStep (x y : Expr Γ N) : Compute (sub x y.succ) (lower (sub x y))
  | gateZero (y : Expr Γ N) : Compute (gate zero y) zero
  | gateStep (x y : Expr Γ N) : Compute (gate x.succ y) y
  | scanZero (f : Expr Γ R) : Compute ((scan f).app zero) one
  | scanStep (f : Expr Γ R) (i : Expr Γ N) :
      Compute ((scan f).app i.succ) (gate (f.app i) ((scan f).app i))
  | barAt (f : Expr Γ R) (i : Expr Γ N) : Compute ((bar f).app i) (sub one (f.app i))

inductive Trace : {Γ : Ctx} → List (Sentence Γ) → Sentence Γ → Prop where
  | hyp {Γ H} {p : Sentence Γ} : p ∈ H → Trace H p
  | intro {Γ H} {p q : Sentence Γ} : Trace (p::H) q → Trace H (.imp p q)
  | mp {Γ H} {p q : Sentence Γ} : Trace H (.imp p q) → Trace H p → Trace H q
  | classical {Γ H} {p : Sentence Γ} : Trace (p.neg::H) .bot → Trace H p
  | left {Γ H} {p q : Sentence Γ} : Trace H (.and p q) → Trace H p
  | right {Γ H} {p q : Sentence Γ} : Trace H (.and p q) → Trace H q
  | gen {Γ H t} {p : Sentence (t::Γ)} {s : Small t} :
      Trace (extend H t) p → Trace H (.all s p)
  | spec {Γ H t} {p : Sentence (t::Γ)} {s : Small t} (x : Expr Γ t) :
      Trace H (.all s p) → Trace H (p.inst x)
  | witness {Γ H t} {p : Sentence (t::Γ)} {s : Small t} (x : Expr Γ t) :
      Trace H (p.inst x) → Trace H (.ex s p)
  | obtain {Γ H t} {q : Sentence Γ} {p : Sentence (t::Γ)} {s : Small t} :
      Trace H (.ex s p) → Trace (p::extend H t) q.wk → Trace H q
  | refl {Γ H} (x : Expr Γ N) : Trace H (.eq x x)
  | sym {Γ H} {x y : Expr Γ N} : Trace H (.eq x y) → Trace H (.eq y x)
  | trans {Γ H} {x y z : Expr Γ N} :
      Trace H (.eq x y) → Trace H (.eq y z) → Trace H (.eq x z)
  | congr {Γ H} {x y : Expr Γ N} (_ : Trace H (.eq x y)) (b : Expr (N::Γ) N) :
      Trace H (.eq (b.inst x) (b.inst y))
  | eqn {Γ H} {x y : Expr Γ N} : Compute x y → Trace H (.eq x y)
  | nz {Γ H} : Trace (Γ := Γ) H (isZero one).neg
  | induct {Γ H} (p : Sentence (N::Γ)) (a : p.QFree) :
      Trace H (p.inst zero) → Trace (p::extend H N) (p.subst Expr.advance) → Trace H (.all num p)

variable {Γ : Ctx} {H J : List (Sentence Γ)} {p q : Sentence Γ}

theorem Trace.mono (d : Trace H p) (h : H ⊆ J) : Trace J p := by
  induction d with
  | hyp m => exact .hyp (h m)
  | intro _ i => exact .intro (i (List.cons_subset_cons _ h))
  | mp _ _ i j => exact .mp (i h) (j h)
  | classical _ i => exact .classical (i (List.cons_subset_cons _ h))
  | left _ i => exact .left (i h)
  | right _ i => exact .right (i h)
  | gen _ i => exact .gen (i (List.map_subset _ h))
  | spec x _ i => exact .spec x (i h)
  | witness x _ i => exact .witness x (i h)
  | obtain _ _ i j => exact .obtain (i h) (j (List.cons_subset_cons _ (List.map_subset _ h)))
  | refl x => exact .refl x
  | sym _ i => exact .sym (i h)
  | trans _ _ i j => exact .trans (i h) (j h)
  | congr _ b i => exact .congr (i h) b
  | eqn e => exact .eqn e
  | nz => exact .nz
  | induct a f _ _ i j =>
    exact .induct a f (i h) (j (List.cons_subset_cons _ (List.map_subset _ h)))

theorem Trace.add (d : Trace H p) : Trace (q::H) p :=
  d.mono (List.subset_cons_of_subset _ (List.Subset.refl _))

theorem top : Trace (p::H) p := .hyp (List.mem_cons_self ..)

theorem Trace.absurd (d : Trace H .bot) : Trace H p := .classical d.add

theorem Trace.arg {x y : Expr Γ N} (d : Trace H (.eq x y)) (f : Expr Γ R) :
    Trace H (.eq (f.app x) (f.app y)) := by
  have s : Trace H (.eq ((f.wk.inst x).app x) ((f.wk.inst y).app y)) :=
    d.congr (f.wk.app (.var .zero))
  rwa [drop,drop] at s

end Idempotent_Ultrafilters.Higher.Lambda.Budget
