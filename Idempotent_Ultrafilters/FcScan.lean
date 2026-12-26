module

public import Idempotent_Ultrafilters.FcNumber

/-!
# A search signal represented by a combinator term

No functional parameter occurs in the definition of the signal.
Two quantifier-free inductions handle its behavior before and after a
zero of the input, respectively.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Search

open Ty Term

variable {rules : ArithmeticRules}

variable {Γ : Ctx} {H : List (Form Γ)}

def update (f : Term Γ R) : Term Γ (low 2) :=
  dist (constant 0 gate) f

def scan (f : Term Γ R) : Term Γ R :=
  app 2 R (app 0 (arr 2 R) .recursor one) (update f)

theorem scan_zero (f : Term Γ R) :
    Proof false H (.eq ((scan f).atNum zero) one) rules := .defining (.recZero _ _)

theorem scan_succ (f : Term Γ R) (n : Term Γ N) :
    Proof false H (.eq ((scan f).atNum n.succ) (gate.two (f.atNum n) ((scan f).atNum n))) rules := by
  have hd : Proof false H (.eq (app 0 R (update f) n)
      (app 0 R (app 0 (low 2) (constant 0 gate) n) (f.atNum n))) rules :=
    .defining (.distribute _ _ _)
  have hc : Proof false H (.eq (app 0 (low 2) (constant 0 gate) n) gate) rules :=
    .defining (.const _ _)
  have hu := hd.trans (hc.fn (n := 0) (t := R) (f.atNum n))
  have hr : Proof false H (.eq ((scan f).atNum n.succ)
      ((update f).two n ((scan f).atNum n))) rules := .defining (.recStep _ _ _)
  exact hr.trans (hu.fn (n := 0) (t := N) _)

theorem gate_congr_l {x y : Term Γ N} (h : Proof false H (.eq x y) rules) (z : Term Γ N) :
    Proof false H (.eq (gate.two x z) (gate.two y z)) rules :=
  (h.arg (n := 0) (t := R) gate).fn (n := 0) (t := N) z

theorem gate_congr_r {x y : Term Γ N} (h : Proof false H (.eq x y) rules) (z : Term Γ N) :
    Proof false H (.eq (gate.two z x) (gate.two z y)) rules :=
  h.arg (n := 0) (t := N) (app 0 R gate z)

theorem gate_fall (a : Term Γ N) : Proof false H (.eq (gate.two a zero) zero) rules := by
  let p : Form (N::Γ) := .eq (gate.two (.var .here) zero) zero
  have ind : Proof false H (.all N p) rules := by
    apply Proof.induction p (.inr (.matrix (.eq _ _)))
    · exact .defining (.gateZero _)
    exact .defining (.gateStep _ _)
  exact .spec a ind

theorem gate_live {a : Term Γ N} (h : Proof false H (isZero a).neg rules) :
    Proof false H (.eq (gate.two a one) one) rules := by
  let k : Term (N::Γ) N := .var .here
  let p : Form (N::Γ) := .imp (isZero k).neg (.eq (gate.two k one) one)
  have ind : Proof false H (.all N p) rules := by
    apply Proof.induction p (.inr (.matrix (.imp (.imp (.eq _ _) .bot) (.eq _ _))))
    · exact .intro (explode (.mp first (.refl zero)))
    exact .intro (.defining (.gateStep _ _))
  exact .mp (.spec a ind) h

theorem scan_first {f : Term Γ R} {n : Term Γ N} (h : Proof false H (isZero (f.atNum n)) rules) :
    Proof false H (isZero ((scan f).atNum n.succ)) rules :=
  (scan_succ f n).trans ((gate_congr_l h _).trans (.defining (.gateZero _)))

theorem scan_later {f : Term Γ R} {n : Term Γ N}
    (h : Proof false H (isZero ((scan f).atNum n)) rules) :
    Proof false H (isZero ((scan f).atNum n.succ)) rules :=
  (scan_succ f n).trans ((gate_congr_r h _).trans (gate_fall _))

def hasZero (v : Var Γ R) : Form Γ :=
  .ex N (isZero (atNum (.var (.there v)) (.var .here)))

def forever (v : Var Γ R) : Form Γ :=
  .all N (.eq ((scan (.var (.there v))).atNum (.var .here)) one)

theorem never_zero (v : Var Γ R) (h : (hasZero v).neg ∈ H) : Proof false H (forever v) rules := by
  let n : Term (N::Γ) N := .var .here
  let f : Term (N::Γ) R := .var (.there v)
  let p : Form (N::Γ) := .eq ((scan f).atNum n) one
  apply Proof.induction p (.inr (.matrix (.eq _ _)))
  · exact scan_zero (.var v)
  · have hn : Proof false (p :: up H N) (hasZero (.there v)).neg rules :=
      .hyp (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,h,rfl⟩))
    have hf : Proof false (p :: up H N) (isZero (f.atNum n)).neg rules :=
      .intro (.mp hn.add (.witness n first))
    have hi : Proof false (p :: up H N) (.eq ((scan f).atNum n) one) rules := first
    exact (scan_succ f n).trans ((gate_congr_r hi _).trans (gate_live hf))

def after (v : Var Γ R) (i : Var Γ N) : Form Γ :=
  .all N (.imp (isZero (diff (.var .here) (.var (.there i)))).neg
    (isZero ((scan (.var (.there v))).atNum (.var .here))))

theorem after_zero (v : Var Γ R) (i : Var Γ N)
    (h : isZero (atNum (.var v) (.var i)) ∈ H) : Proves H (after v i) := by
  let n : Term (N::Γ) N := .var .here
  let f : Term (N::Γ) R := .var (.there v)
  let k : Term (N::Γ) N := .var (.there i)
  let p := Form.imp (isZero (diff n k)).neg (isZero ((scan f).atNum n))
  apply Proof.induction p (.inr (.matrix (.imp (.imp (.eq _ _) .bot) (.eq _ _))))
  · exact .intro (explode (.mp first (zero_diff (.var i))))
  · let q := (isZero (diff n.succ k)).neg
    let r := isZero (diff n k)
    apply Proof.intro
    apply Fc.split r
    · have hp : Proves (r::q::p::up H N) (.eq n k) :=
        boundary first (Proof.add first)
      have hx : Proves (up H N) (isZero (f.atNum k)) :=
        .hyp (List.mem_map.mpr ⟨_,h,rfl⟩)
      exact scan_first ((hp.arg (n := 0) (t := N) f).trans hx.add.add.add)
    · exact scan_later (.mp (Proof.add (Proof.add first)) first)

def minus (x : Term Γ N) :=
  (un (fun a => 1 - a) (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id)).atNum x

theorem bar_eval (x : Term Γ R) (k : Term Γ N) :
    Proof false H (.eq ((bar x).atNum k) (minus (x.atNum k))) rules := by
  let g : Term Γ R := un (fun a => 1 - a) (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id)
  have hc : Proof false H (.eq (app 0 R (constant 0 g) k) g) rules := .defining (.const _ _)
  have hd : Proof false H (.eq ((bar x).atNum k)
      (atNum (app 0 R (constant 0 g) k) (x.atNum k))) rules := .defining (.distribute _ _ _)
  exact hd.trans (hc.fn (n := 0) (t := N) _)

theorem barred {x : Term Γ R} {k : Term Γ N} (h : Proof false H (isZero (x.atNum k)) rules)
    (g : Proof false H (isZero ((bar x).atNum k)) rules) : Proof false H .bot rules := by
  let u : Term Γ R := un (fun a => 1 - a) (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id)
  have hm : Proof false H (.eq (minus zero) one) rules :=
    .defining .bitZero
  have he := (bar_eval (H := H) x k).trans ((h.arg (n := 0) (t := N) u).trans hm)
  exact .mp one_ne_zero (he.sym.trans g)

end Idempotent_Ultrafilters.Higher.Fc.Search
