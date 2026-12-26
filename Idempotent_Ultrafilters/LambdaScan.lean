module

public import Idempotent_Ultrafilters.LambdaSignal

/-! # A bounded search signal by type-zero recursion -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Search

open Term

variable {Γ : Ctx} {H : List (Form Γ)} {rules : ArithmeticRules}

def update (f : Term Γ R) : Term Γ (N ⇒ₜ R) :=
  .lam (.app signal (.app f.wk (.var .zero)))

def scan (f : Term Γ R) : Term Γ R :=
  .lam (.recursor one (update f).wk (.var .zero))

def value (f : Term Γ R) (n : Term Γ N) := recursor one (update f) n

theorem scan_beta (f : Term Γ R) (n : Term Γ N) :
    Proof false H (.eq ((scan f).app n) (value f n)) rules := by
  let body : Term (N::Γ) N := .recursor one (update f).wk (.var .zero)
  have h : Proof false H (.eq ((scan f).app n) (recursor one ((update f).wk.inst n) n)) rules :=
    .defining (.beta body n)
  rw [drop_wk] at h
  exact h

theorem scan_zero (f : Term Γ R) :
    Proof false H (.eq ((scan f).app zero) one) rules :=
  (scan_beta f zero).trans (.defining (.recZero _ _))

theorem min_congr_l {x y : Term Γ N} (h : Proves H (.eq x y)) (z : Term Γ N) :
    Proves H (.eq (imin x z) (imin y z)) := by
  let p : Form (N::Γ) := .eq (imin x.wk z.wk) (imin (.var .zero) z.wk)
  have h₀ : Proves H (.eq (imin (x.wk.inst x) (z.wk.inst x)) (imin x (z.wk.inst x))) := by
    rw [drop_wk]
    exact Proof.eqRefl _
  have h₁ : Proves H (.eq (imin (x.wk.inst y) (z.wk.inst y)) (imin y (z.wk.inst y))) :=
    .replace p h h₀
  simpa only [drop_wk] using h₁

theorem min_congr_r {x y : Term Γ N} (h : Proves H (.eq x y)) (z : Term Γ N) :
    Proves H (.eq (imin z x) (imin z y)) :=
  h.arg (mn.app z)

theorem scan_succ (f : Term Γ R) (n : Term Γ N) :
    Proof false H (.eq ((scan f).app n.succ)
      ((signal.app (f.app n)).app ((scan f).app n))) rules := by
  let body : Term (N::Γ) R := .app signal (.app f.wk (.var .zero))
  have hu : Proof false H (Equal R ((update f).app n)
      (signal.app ((f.wk.inst n).app n))) rules :=
    .defining (.beta body n)
  rw [drop_wk] at hu
  have hr : Proof false H (.eq (value f n.succ) (((update f).app n).app (value f n))) rules :=
    .defining (.recStep _ _ _)
  exact (scan_beta f n.succ).trans (hr.trans ((hu.fn (value f n)).trans
    ((scan_beta f n).sym.arg (signal.app (f.app n)))))

theorem scan_first {f : Term Γ R} {n : Term Γ N}
    (h : Proof false H (isZero (f.app n)) rules) :
    Proof false H (isZero ((scan f).app n.succ)) rules :=
  (scan_succ f n).trans (signal_first h _)

theorem scan_later {f : Term Γ R} {n : Term Γ N}
    (h : Proof false H (isZero ((scan f).app n)) rules) :
    Proof false H (isZero ((scan f).app n.succ)) rules :=
  (scan_succ f n).trans (signal_later _ h)

def hasZero (v : Var Γ R) : Form Γ :=
  .ex N (isZero (app (.var (.succ v)) (.var .zero)))

def forever (v : Var Γ R) : Form Γ :=
  .all N (.eq ((scan (.var (.succ v))).app (.var .zero)) one)

theorem never_zero (v : Var Γ R) (h : (hasZero v).neg ∈ H) :
    Proof false H (forever v) rules := by
  let n : Term (N::Γ) N := .var .zero
  let f : Term (N::Γ) R := .var (.succ v)
  let p : Form (N::Γ) := .eq ((scan f).app n) one
  apply Proof.induction p (.inr (.eq _ _))
  · exact scan_zero (.var v)
  · have hn : Proof false (p :: up H N) (hasZero (.succ v)).neg rules :=
      .hyp (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,h,rfl⟩))
    have hf : Proof false (p :: up H N) (isZero (f.app n)).neg rules :=
      .intro (.mp hn.add (.witness n first))
    have hi : Proof false (p :: up H N) (.eq ((scan f).app n) one) rules := first
    exact (scan_succ f n).trans ((signal_nonzero hf _).trans hi)

def after (v : Var Γ R) (i : Var Γ N) : Form Γ :=
  .all N (.imp (isZero (diff (.var .zero) (.var (.succ i)))).neg
    (isZero ((scan (.var (.succ v))).app (.var .zero))))

theorem after_zero (v : Var Γ R) (i : Var Γ N)
    (h : isZero (app (.var v) (.var i)) ∈ H) : Proves H (after v i) := by
  let n : Term (N::Γ) N := .var .zero
  let f : Term (N::Γ) R := .var (.succ v)
  let k : Term (N::Γ) N := .var (.succ i)
  let p := Form.imp (isZero (diff n k)).neg (isZero ((scan f).app n))
  apply Proof.induction p (.inr (.imp (.imp (.eq _ _) .bot) (.eq _ _)))
  · exact .intro (explode (.mp first (zero_diff (.var i))))
  · let q := (isZero (diff n.succ k)).neg
    let r := isZero (diff n k)
    apply Proof.intro
    apply Lambda.split r
    · have hp : Proves (r::q::p::up H N) (.eq n k) :=
        boundary first (Proof.add first)
      have hx : Proves (up H N) (isZero (f.app k)) :=
        .hyp (List.mem_map.mpr ⟨_,h,rfl⟩)
      exact scan_first ((hp.arg f).trans hx.add.add.add)
    · exact scan_later (.mp (Proof.add (Proof.add first)) first)

theorem minusPrim : Primrec fun a : ℕ => 1 - a :=
  Primrec.nat_sub.comp (Primrec.const 1) Primrec.id

def minus (x : Term Γ N) := (prim minusPrim).app x

theorem bar_eval (x : Term Γ R) (k : Term Γ N) :
    Proves H (.eq ((bar x).app k) (minus (x.app k))) := by
  let body : Term (N::Γ) N := minus (x.wk.app (.var .zero))
  have h : Proves H (.eq ((bar x).app k) (minus ((x.wk.inst k).app k))) :=
    .defining (.beta body k)
  rw [drop_wk] at h
  exact h

theorem barred {x : Term Γ R} {k : Term Γ N} (h : Proves H (isZero (x.app k)))
    (g : Proves H (isZero ((bar x).app k))) : Proves H .bot := by
  have hm : Proves H (.eq (minus zero) one) :=
    .defining (.arithmetic (.prim minusPrim .zero) (.succ .zero) (PrimEquation.complete (fun _ => rfl)) (fun _ => zero))
  have he := (bar_eval (H := H) x k).trans ((h.arg (.prim minusPrim)).trans hm)
  exact .mp one_ne_zero (he.sym.trans g)

end Idempotent_Ultrafilters.Higher.Lambda.Search
