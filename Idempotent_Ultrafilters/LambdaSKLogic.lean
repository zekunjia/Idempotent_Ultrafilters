module

public import Idempotent_Ultrafilters.LambdaSKSyntax

/-! # Deduction in the finite-type combinatory language

The logical rules maintain admissible formula formation. Conversion of
terms and contexts is exposed explicitly, with numerical successor used
only as an applied constant.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.SK

variable {Γ Δ : Ctx} {σ τ : Ty} {p q r : Form Γ}

inductive EqForm : {Γ : Ctx} → Form Γ → Form Γ → Prop where
  | eq {Γ : Ctx} {x x' y y' : Term Γ N} : Conv x x' → Conv y y' → EqForm (.eq x y) (.eq x' y')
  | bot {Γ : Ctx} : EqForm (Γ := Γ) .bot .bot
  | imp {Γ : Ctx} {p p' q q' : Form Γ} : EqForm p p' → EqForm q q' → EqForm (.imp p q) (.imp p' q')
  | and {Γ : Ctx} {p p' q q' : Form Γ} : EqForm p p' → EqForm q q' → EqForm (.and p q) (.and p' q')
  | all {Γ : Ctx} {σ : Ty} {p q : Form (σ::Γ)} : EqForm p q → EqForm (.all σ p) (.all σ q)
  | ex {Γ : Ctx} {σ : Ty} {p q : Form (σ::Γ)} : EqForm p q → EqForm (.ex σ p) (.ex σ q)

abbrev Legal (p : Form Γ) := EqForm p p

namespace EqForm

theorem symm (d : EqForm p q) : EqForm q p := by
  induction d with
  | eq a b => exact .eq a.symm b.symm
  | bot => exact .bot
  | imp _ _ ih jh => exact .imp ih jh
  | and _ _ ih jh => exact .and ih jh
  | all _ ih => exact .all ih
  | ex _ ih => exact .ex ih

theorem trans (d : EqForm p q) (e : EqForm q r) : EqForm p r := by
  induction d with
  | eq a b => cases e with | eq c f => exact .eq (a.trans c) (b.trans f)
  | bot => cases e; exact .bot
  | imp _ _ ih jh => cases e with | imp a b => exact .imp (ih a) (jh b)
  | and _ _ ih jh => cases e with | and a b => exact .and (ih a) (jh b)
  | all _ ih => cases e with | all a => exact .all (ih a)
  | ex _ ih => cases e with | ex a => exact .ex (ih a)

theorem left (d : EqForm p q) : Legal p := d.trans d.symm

theorem right (d : EqForm p q) : Legal q := d.symm.trans d

theorem subst (d : EqForm p q) {ρ : Subst Γ Δ} (h : Map ρ) :
    EqForm (p.subst ρ) (q.subst ρ) := by
  induction d generalizing Δ with
  | eq a b =>
    exact .eq (a.subst (r := ρ) (t := ρ) (fun v => .refl (h v)))
      (b.subst (r := ρ) (t := ρ) (fun v => .refl (h v)))
  | bot => exact .bot
  | imp _ _ ih jh => exact .imp (ih h) (jh h)
  | and _ _ ih jh => exact .and (ih h) (jh h)
  | all _ ih => exact .all (ih h.lift)
  | ex _ ih => exact .ex (ih h.lift)

theorem wk (d : EqForm p q) : EqForm (p.wk (τ := τ)) q.wk :=
  d.subst (ρ := fun v => .var (.succ v)) (fun v => Fit.var v.succ)

theorem inst {p q : Form (σ::Γ)} (d : EqForm p q) {x : Term Γ σ} (h : Fit x) :
    EqForm (p.inst x) (q.inst x) :=
  d.subst (Map.single h)

end EqForm

def advance : Subst (N::Γ) (N::Γ)
  | _, .zero => .app .suc (.var .zero)
  | _, .succ v => .var (.succ v)

inductive Derive : {Γ : Ctx} → List (Form Γ) → Form Γ → Prop where
  | hyp {Γ H} {p : Form Γ} (h : p ∈ H) (hp : Legal p) : Derive H p
  | intro {Γ H} {p q : Form Γ} (hp : Legal p) : Derive (p::H) q → Derive H (.imp p q)
  | mp {Γ H} {p q : Form Γ} : Derive H (.imp p q) → Derive H p → Derive H q
  | classical {Γ H} {p : Form Γ} (hp : Legal p) : Derive (p.neg::H) .bot → Derive H p
  | conj {Γ H} {p q : Form Γ} : Derive H p → Derive H q → Derive H (.and p q)
  | left {Γ H} {p q : Form Γ} : Derive H (.and p q) → Derive H p
  | right {Γ H} {p q : Form Γ} : Derive H (.and p q) → Derive H q
  | gen {Γ H t} {p : Form (t::Γ)} : Derive (up H t) p → Derive H (.all t p)
  | spec {Γ H t} {p : Form (t::Γ)} (x : Term Γ t) (hx : Fit x) :
      Derive H (.all t p) → Derive H (p.inst x)
  | witness {Γ H t} {p : Form (t::Γ)} (x : Term Γ t) (hx : Fit x) (hp : Legal p) :
      Derive H (p.inst x) → Derive H (.ex t p)
  | obtain {Γ H t} {q : Form Γ} {p : Form (t::Γ)} (hq : Legal q) :
      Derive H (.ex t p) → Derive (p::up H t) q.wk → Derive H q
  | refl {Γ H t} (x : Term Γ t) (hx : Fit x) : Derive H (Equal t x x)
  | replace {Γ H t} {x y : Term Γ t} (p : Form (t::Γ))
      (hp : Legal p) (hx : Fit x) (hy : Fit y) :
      Derive H (Equal t x y) → Derive H (p.inst x) → Derive H (p.inst y)
  | conv {Γ H t} {x y : Term Γ t} (e : Conv x y) : Derive H (Equal t x y)
  | convert {Γ H} {p q : Form Γ} (a : Derive H p) (e : EqForm p q) : Derive H q
  | context {Γ H K} {p : Form Γ} (a : Derive H p) (e : List.Forall₂ EqForm H K) : Derive K p
  | nonzero {Γ H} (x : Term Γ N) (hx : Fit x) : Derive H (Form.eq (.app .suc x) .zero).neg
  | injective {Γ H} (x y : Term Γ N) (hx : Fit x) (hy : Fit y) :
      Derive H (.imp (.eq (.app .suc x) (.app .suc y)) (.eq x y))
  | induction {Γ H} (p : Form (N::Γ)) (h : QF p) (hp : Legal p) :
      Derive H (p.inst .zero) → Derive (p::up H N) (p.subst advance) → Derive H (.all N p)
  | ac {Γ H} (p : Form (N::R::Γ)) (h : QF p) (hp : Legal p) : Derive H (choice R p)

end Idempotent_Ultrafilters.Higher.Lambda.SK
