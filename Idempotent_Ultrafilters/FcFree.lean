module

public import Idempotent_Ultrafilters.FcProof
public import Idempotent_Ultrafilters.RecursiveCompile

/-! # Free functionals and scalar choice in the combinator language -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

open Ty Term

variable {Γ : Ctx}

def isZero (a : Term Γ N) : Form Γ := .eq a (.num 0)

def un (f : ℕ → ℕ) (h : Primrec f) : Term Γ R := .prim 0 f h
def bin (f : ℕ → ℕ → ℕ) (h : Primrec₂ f) : Term Γ (low 2) := .prim 1 (Function.uncurry f) h

def test₂ (f : ℕ → ℕ → ℕ) (h : Primrec₂ f) (a b : Term Γ N) :=
  (bin f h).two a b

theorem test₂_eval (f : ℕ → ℕ → ℕ) (h : Primrec₂ f) (a b : Term Γ N) (e : Env Γ) :
    (test₂ f h a b).eval e = f (a.eval e) (b.eval e) := rfl

def bar (x : Term Γ R) : Term Γ R :=
  dist (constant 0 (un (fun a => 1 - a) (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id))) x

def sign (x : Term Γ R) : Term Γ R :=
  dist (constant 0 (un (fun a => min a 1) (Primrec.nat_min.comp Primrec.id (Primrec.const 1)))) x

def cap (x y : Term Γ R) : Term Γ R :=
  dist (dist (constant 0 (bin max Primrec.nat_max)) x) y

def mem (u : Term Γ F) (x : Term Γ R) : Form Γ := isZero (u.atFun x)

def bit (x : Term Γ R) : Form Γ :=
  .all N (isZero (test₂ Nat.sub Primrec.nat_sub (x.wk.atNum (.var .here)) (.num 1)))

def free (u : Term Γ F) : Form Γ :=
  let x : Term (R::Γ) R := .var .here
  let y : Term (R::R::Γ) R := .var .here
  let z : Term (N::N::R::Γ) N := .var .here
  let w : Term (N::N::R::Γ) N := .var (.there .here)
  .and (.all R ((mem u.wk x).or (mem u.wk (bar x)))) <|
  .and (.all R (.all R (.imp (mem u.wk.wk (cap x.wk y)) (mem u.wk.wk y)))) <|
  .and (.all R (.all R (.imp (mem u.wk.wk x.wk) (.imp (mem u.wk.wk y)
    (mem u.wk.wk (cap x.wk y)))))) <|
  .and (.all R (.imp (mem u.wk x) (.all N (.ex N
    (.and (isZero (test₂ Nat.sub Primrec.nat_sub z w)).neg (isZero (x.wk.wk.atNum z))))))) <|
  .all R (.eq (u.wk.atFun x) (u.wk.atFun (sign x)))

theorem bit_iff (x : Term Γ R) (e : Env Γ) :
    (bit x).holds e ↔ ∀ n, (x.eval e).val n ≤ 1 := by
  change (∀ n : Val N, Nat.sub ((x.wk.eval (push (t := N) n e)).val n) 1 = 0) ↔ _
  exact forall_congr' fun n => by
    rw [Term.eval_wk]
    exact Nat.sub_eq_zero_iff_le

theorem mem_iff (u : Term Γ F) (x : Term Γ R) (e : Env Γ) :
    (mem u x).holds e ↔ u.eval e (x.eval e) = (0 : ℕ) := Iff.rfl

theorem free_iff (u : Term Γ F) (e : Env Γ) :
    (free u).holds e ↔ recursiveReals.FreeUF (u.eval e) := by
  have hw (x : Val R) : u.wk.eval (push x e) = u.eval e := u.eval_wk x e
  have hw' (x y : Val R) : u.wk.wk.eval (push y (push x e)) = u.eval e :=
    (u.wk.eval_wk y (push x e)).trans (hw x)
  simp only [free,Form.holds,Form.holds_or,mem_iff,Term.eval_fun,hw',hw]
  constructor
  · rintro ⟨he,hu,hi,hb,hn⟩
    refine ⟨he,hu,hi,?_,hn⟩
    intro x hx n
    obtain ⟨k,hk,hz⟩ := hb x hx n
    exact ⟨k,lt_of_not_ge (fun h => hk (Nat.sub_eq_zero_of_le h)),hz⟩
  · intro h
    refine ⟨h.either,h.upward,h.inter,?_,h.normalize⟩
    intro x hx n
    obtain ⟨k,hk,hz⟩ := h.unbounded x hx n
    exact ⟨k,fun he => (not_le_of_gt hk) (Nat.sub_eq_zero_iff_le.mp he),hz⟩

/-- This single numerical equation has two bound variables n,x and a
functional parameter. The combinator K turns x into a constant real. -/
def scalarMatrix : Form [N,N,F] :=
  .eq (Term.atFun (.var (.there (.there .here))) (constant 0 (.var (.there .here)))) (.var .here)

theorem no_scalar_choice : ¬ Derives [] (.all F (choice 0 scalarMatrix)) := by
  intro h
  obtain ⟨u,_,hu⟩ := no_scalar_section
  have hc := (choice_iff 0 scalarMatrix _).mp (sound h u)
  obtain ⟨g,hg⟩ := hc (fun x => ⟨u (recursiveReals.scalar x),rfl⟩)
  exact hu ⟨g,fun n => (show u (recursiveReals.scalar n) = g.val n from hg n).symm⟩

end Idempotent_Ultrafilters.Higher.Fc
