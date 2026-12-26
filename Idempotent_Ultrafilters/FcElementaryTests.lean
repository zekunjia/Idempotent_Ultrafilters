module

public import Idempotent_Ultrafilters.FcElementaryBracket
public import Idempotent_Ultrafilters.FcCoreSearch

/-! # Boolean tests using elementary equations only -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

open Ty Term Search

variable {Γ : Ctx} {H : List (Form Γ)} {p q r s : Form Γ} {rules : ArithmeticRules}

theorem Proof.chain (h : Proof false H (p.iff q) rules) (g : Proof false H (q.iff r) rules) :
    Proof false H (p.iff r) rules :=
  .conj (.intro (.mp g.left.add (.mp h.left.add first)))
    (.intro (.mp h.right.add (.mp g.right.add first)))

theorem Proof.impIff (h : Proof false H (p.iff q) rules) (g : Proof false H (r.iff s) rules) :
    Proof false H ((Form.imp p r).iff (.imp q s)) rules :=
  .conj (.intro (.intro (.mp g.left.add.add (.mp (Proof.add first) (.mp h.right.add.add first)))))
    (.intro (.intro (.mp g.right.add.add (.mp (Proof.add first) (.mp h.left.add.add first)))))

theorem Proof.negIff (h : Proof false H (p.iff q) rules) :
    Proof false H (p.neg.iff q.neg) rules :=
  h.impIff (r := .bot) (s := .bot) (.conj (.intro first) (.intro first))

theorem Proof.atNew {t : Ty} {p : Form (t::Γ)} (h : Proof false H (.all t p) rules) :
    Proof false (up H t) p rules := by
  have e := Proof.spec (.var .here) (h.wk t)
  change Proof false _ ((p.subst (lift
    (fun v => .var (Var.there (s := t) v)))).inst (.var .here)) rules at e
  rwa [Form.inst_up] at e

theorem Proof.exImp {t : Ty} {p q : Form (t::Γ)}
    (h : Proof false (up H t) (.imp p q) rules) :
    Proof false H (.imp (.ex t p) (.ex t q)) rules := by
  apply Proof.intro
  apply Proof.obtain first
  change Proof false (p::(Form.ex t p).wk::up H t)
    (.ex t (q.subst (lift (fun v => .var (Var.there (s := t) v))))) rules
  apply Proof.witness (.var .here)
  rw [Form.inst_up]
  exact .mp h.add.add first

theorem Proof.exIff {t : Ty} {p q : Form (t::Γ)}
    (h : Proof false (up H t) (p.iff q) rules) :
    Proof false H ((Form.ex t p).iff (.ex t q)) rules :=
  .conj (Proof.exImp h.left) (Proof.exImp h.right)

namespace SmallSearch

theorem zero_congr {a b : Term Γ N} (e : BasicProof H (.eq a b)) :
    BasicProof H ((isZero a).iff (isZero b)) :=
  .conj (.intro (e.sym.add.trans first)) (.intro (e.add.trans first))

theorem live {a : Term Γ N} (d : BasicProof H (isZero a).neg) (b : Term Γ N) :
    BasicProof H (.eq (gate.two a b) b) := by
  let i : Term (N::Γ) N := .var .here
  let p : Form (N::Γ) := .imp (isZero i).neg (.eq (gate.two i b.wk) b.wk)
  have t : BasicProof H (.all N p) := by
    apply Proof.induction p (.inr (.matrix (.imp (.imp (.eq _ _) .bot) (.eq _ _))))
    · exact .intro (explode (.mp first (.refl zero)))
    exact .intro (.defining (.gateStep i (b.wk.subst advance)))
  have e : BasicProof H (.imp (isZero a).neg
      (.eq (gate.two a (b.wk.subst (plug a))) (b.wk.subst (plug a)))) := t.spec a
  rw [Term.drop_wk] at e
  exact .mp e d

theorem flip_iff (a : Term Γ N) :
    BasicProof H ((isZero (minus a)).iff (isZero a).neg) := by
  apply Proof.conj
  · apply Proof.intro
    apply Proof.intro
    have e : BasicProof (isZero a :: isZero (minus a) :: H) (.eq (minus a) one) :=
      (Proof.arg (n := 0) (t := N) first complementBit).trans (.defining .bitZero)
    exact .mp one_ne_zero (e.sym.trans (Proof.add first))
  · let i : Term (N::Γ) N := .var .here
    let p : Form (N::Γ) := .imp (isZero i).neg (isZero (minus i))
    have d : BasicProof H (.all N p) := by
      apply Proof.induction p (.inr (.matrix (.imp (.imp (.eq _ _) .bot) (.eq _ _))))
      · exact .intro (explode (.mp first (.refl zero)))
      exact .intro (.defining (.bitStep i))
    exact d.spec a

theorem imply_iff (a b : Term Γ N) :
    BasicProof H ((isZero (gate.two (minus a) b)).iff (.imp (isZero a) (isZero b))) := by
  apply Proof.conj
  · apply Proof.intro
    apply Proof.intro
    have g : BasicProof (isZero a :: isZero (gate.two (minus a) b) :: H)
        (isZero (minus a)).neg :=
      .intro (.mp (.mp (flip_iff a).left first) (Proof.add first))
    exact (live g b).sym.trans (Proof.add first)
  · apply Proof.intro
    apply Fc.split (isZero a)
    · exact (gate_congr_r (.mp (Proof.add first) first) _).trans (gate_fall _)
    · exact (gate_congr_l (.mp (flip_iff a).right first) b).trans (.defining (.gateZero b))

theorem conjunction (p q : Form Γ) : BasicProof H ((Form.imp p q.neg).neg.iff (.and p q)) := by
  apply Proof.conj
  · apply Proof.intro
    apply Proof.conj
    · exact .classical (.mp (Proof.add first)
        (.intro (explode (.mp (Proof.add first) first))))
    · exact .classical (.mp (Proof.add first) (.intro (Proof.add first)))
  · exact .intro (.intro (.mp (.mp first (.left (Proof.add first))) (.right (Proof.add first))))

end SmallSearch

end Idempotent_Ultrafilters.Higher.Fc
