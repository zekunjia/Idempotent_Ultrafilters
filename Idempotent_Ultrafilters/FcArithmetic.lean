module

public import Idempotent_Ultrafilters.FcFree

/-!
# Translating arithmetic definitions into typed syntax

The output has only the supplied free variables. The translation gives
a syntactic certificate excluding high-type operations, combinators,
recursors, higher-type equations and higher-type quantifiers.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

open Encodable Ty Term

inductive Numeric : {Γ : Ctx} → {k : ℕ} → Term Γ (low k) → Prop where
  | var {Γ k} (v : Var Γ (low k)) : Numeric (.var v)
  | num {Γ} (n : ℕ) : Numeric (Γ := Γ) (.num n)
  | prim {Γ k} {f : Args k → ℕ} {h : Primrec f} : Numeric (Γ := Γ) (.prim k f h)
  | app {Γ k} {f : Term Γ (low (k+1))} {a : Term Γ N} :
      Numeric f → Numeric a → Numeric (.app 0 (low k) f a)

inductive Elementary : {Γ : Ctx} → Form Γ → Prop where
  | eq {Γ} {a b : Term Γ N} : Numeric a → Numeric b → Elementary (.eq a b)
  | bot {Γ} : Elementary (Γ := Γ) .bot
  | imp {Γ} {p q : Form Γ} : Elementary p → Elementary q → Elementary (.imp p q)
  | and {Γ} {p q : Form Γ} : Elementary p → Elementary q → Elementary (.and p q)
  | ex {Γ} {p : Form (N::Γ)} : Elementary p → Elementary (.ex N p)
  | all {Γ} {p : Form (N::Γ)} : Elementary p → Elementary (.all N p)

variable {Γ : Ctx} {k : ℕ}

theorem Numeric.wk {x : Term Γ (low k)} (h : Numeric x) : Numeric (x.wk (u := N)) := by
  induction h with
  | var => exact .var _
  | num => exact .num _
  | prim => exact .prim
  | app _ _ ih jh => exact .app ih jh

variable {α : Type} [Primcodable α] {p : α → Set ℕ → Prop}

theorem translate (hp : Arithmetic p) (x : Term Γ R) (w : Term Γ N)
    (hx : Numeric x) (hw : Numeric w) :
    ∃ q : Form Γ, Elementary q ∧ ∀ (e : Env Γ) (a : α), w.eval e = encode a →
      (q.holds e ↔ p a (zeros (x.eval e).val)) := by
  induction hp generalizing Γ with
  | @atom α _ p h =>
    classical
    obtain ⟨f,hf,he⟩ := Internal.Truth.prim_lift (Primrec.ite h (Primrec.const (0:ℕ)) (Primrec.const 1))
    refine ⟨isZero ((un f hf).atNum w),.eq (.app .prim hw) (.num _),?_⟩
    intro e a ha
    change f (w.eval e) = 0 ↔ p a
    rw [ha,he]
    by_cases hpa : p a <;> simp [hpa]
  | @input α _ t h =>
    obtain ⟨f,hf,he⟩ := Internal.Truth.prim_lift h
    refine ⟨isZero (x.atNum ((un f hf).atNum w)),.eq (.app hx (.app .prim hw)) (.num _),?_⟩
    intro e a ha
    change (x.eval e).val (f (w.eval e)) = 0 ↔ (x.eval e).val (t a) = 0
    rw [ha,he]
  | neg _ ih =>
    obtain ⟨q,hq,he⟩ := ih x w hx hw
    exact ⟨q.neg,.imp hq .bot,fun e a ha => not_congr (he e a ha)⟩
  | conj _ _ ih jh =>
    obtain ⟨q,hq,he⟩ := ih x w hx hw
    obtain ⟨r,hr,hf⟩ := jh x w hx hw
    exact ⟨.and q r,.and hq hr,fun e a ha => and_congr (he e a ha) (hf e a ha)⟩
  | @ex α _ p _ ih =>
    let w' : Term (N::Γ) N := test₂ Nat.pair Primrec₂.natPair w.wk (.var .here)
    have hw' : Numeric w' := .app (.app .prim hw.wk) (.var _)
    obtain ⟨q,hq,he⟩ := ih x.wk w' hx.wk hw'
    refine ⟨.ex N q,.ex hq,?_⟩
    intro e a ha
    refine exists_congr fun n : ℕ => ?_
    have hpair : w'.eval (push (t := N) n e) = encode (a,n) := by
      change Nat.pair (w.wk.eval (push (t := N) n e)) n = Nat.pair (encode a) n
      exact congrArg (fun y => Nat.pair y n) ((w.eval_wk _ _).trans ha)
    refine (he _ _ hpair).trans ?_
    exact Iff.of_eq (congrArg (fun f : Val R => p (a,n) (zeros f.val)) (x.eval_wk (u := N) n e))

theorem arithmetic_definition :
    ∃ p : Form [R], Elementary p ∧ ∀ x : recursiveReals.Real,
      p.holds (push (t := R) x emptyEnv) ↔ recursiveUF x = 0 := by
  obtain ⟨q,hq,he⟩ := translate Arithmetic.accepts (Γ := [R]) (.var .here)
    (.num (encode ())) (.var _) (.num _)
  exact ⟨q,hq,fun x => (he (push (t := R) x emptyEnv) () rfl).trans
    (recursiveUF_iff x).symm⟩

def Dis (u : Term Γ F) (q : Form (R::Γ)) : Form Γ :=
  .ex R (.and (bit (.var .here)) ((mem u.wk (.var .here)).iff q).neg)

theorem dis_iff (u : Term Γ F) (q : Form (R::Γ)) (e : Env Γ) :
    (Dis u q).holds e ↔ ∃ x : recursiveReals.Real, (∀ n, x.val n ≤ 1) ∧
      ¬ (u.eval e x = (0:ℕ) ↔ q.holds (push (t := R) x e)) := by
  refine exists_congr fun x => and_congr (bit_iff _ _) ?_
  rw [Form.holds_neg,Form.holds_iff,mem_iff,Term.eval_wk]
  rfl

def instanceArithmetic (p : Form [R]) : Form [] :=
  let u : Term [F] F := .var .here
  .all F (.imp (free u) (Dis u (p.subst (lift (Γ := []) (Δ := [F]) (fun v => nomatch v)))))

theorem one_input (p : Form [R]) (σ : Sub [] Γ) (x : Val R) (e : Env Γ) :
    (p.subst (lift σ)).holds (push x e) ↔ p.holds (push x emptyEnv) := by
  have hempty : (fun {t} (v : Var [] t) => (σ v).eval e) = (emptyEnv : Env []) := by
    funext t v
    cases v
  rw [Form.holds_subst,eval_lift,hempty]

/-- One fixed arithmetic sentence with no set parameters beyond its
input defeats the proposed disagreement scheme. -/
theorem arithmetic_counterexample :
    ∃ p : Form [R], Elementary p ∧ ¬ (instanceArithmetic p).holds emptyEnv := by
  obtain ⟨p,hp,he⟩ := arithmetic_definition
  refine ⟨p,hp,?_⟩
  intro d
  let e : Env [F] := push (t := F) recursiveUF emptyEnv
  let u : Term [F] F := .var .here
  have hf := (free_iff u e).mpr recursiveUF_free
  obtain ⟨x,_,hx⟩ := (dis_iff _ _ _).mp (d recursiveUF hf)
  apply hx
  exact (he x).symm.trans (one_input p (fun v => nomatch v) x e).symm

theorem no_arithmetic_disagreement :
    ∃ p : Form [R], Elementary p ∧ ¬ Derives [] (instanceArithmetic p) := by
  obtain ⟨p,hp,h⟩ := arithmetic_counterexample
  exact ⟨p,hp,fun d => h (sound d)⟩

end Idempotent_Ultrafilters.Higher.Fc
