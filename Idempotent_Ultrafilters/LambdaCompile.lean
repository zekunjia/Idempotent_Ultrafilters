module

public import Idempotent_Ultrafilters.LambdaFormSubst

/-!
# Compiling numerical formulas with a type-two search operator

Zero indicates truth. The translations are terms of the object language:
each quantifier uses a single search on the predicate compiled in the
extended context. The correctness statements require numerical quantifiers
but impose no restriction on the finite types of the parameters.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ : Ctx}

def Searches (μ : F.den) : Prop :=
  ∀ f : R.den, (∃ n : ℕ, f n = 0) → f (μ f) = 0

namespace Compile

def eqCode (a b : Term Γ N) : Term Γ N :=
  .app (.app (.bin (Primrec.ite (Primrec.eq (α := ℕ)) (Primrec.const (0 : ℕ))
    (Primrec.const 1)).to₂) a) b

def notCode (a : Term Γ N) : Term Γ N :=
  .app (.prim (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id)) a

def impCode (a b : Term Γ N) : Term Γ N :=
  .app (.app (.bin Primrec.nat_min) (notCode a)) b

def andCode (a b : Term Γ N) : Term Γ N :=
  .app (.app (.bin Primrec.nat_max) a) b

def exCode (m : Term Γ F) (a : Term (N :: Γ) N) : Term Γ N :=
  .app (.lam a) (.app m (.lam a))

def allCode (m : Term Γ F) (a : Term (N :: Γ) N) : Term Γ N :=
  notCode (exCode m (notCode a))

theorem eqCode_iff (a b : Term Γ N) (e : ctx Γ) :
    (eqCode a b).interp e = 0 ↔ a.interp e = b.interp e := by
  let x : ℕ := a.interp e
  let y : ℕ := b.interp e
  change (if x = y then (0 : ℕ) else 1) = 0 ↔ x = y
  simp

theorem notCode_iff (a : Term Γ N) (e : ctx Γ) :
    (notCode a).interp e = 0 ↔ ¬ a.interp e = 0 := by
  let x : ℕ := a.interp e
  change 1 - x = 0 ↔ ¬ x = 0
  omega

theorem impCode_iff (a b : Term Γ N) (e : ctx Γ) :
    (impCode a b).interp e = 0 ↔ (a.interp e = 0 → b.interp e = 0) := by
  let x : ℕ := a.interp e
  let y : ℕ := b.interp e
  change min (1 - x) y = 0 ↔ (x = 0 → y = 0)
  omega

theorem andCode_iff (a b : Term Γ N) (e : ctx Γ) :
    (andCode a b).interp e = 0 ↔ a.interp e = 0 ∧ b.interp e = 0 := by
  let x : ℕ := a.interp e
  let y : ℕ := b.interp e
  change max x y = 0 ↔ x = 0 ∧ y = 0
  omega

theorem exCode_iff (m : Term Γ F) (a : Term (N :: Γ) N) (e : ctx Γ)
    (hm : Searches (m.interp e)) :
    (exCode m a).interp e = 0 ↔ ∃ n : ℕ, a.interp (e,n) = 0 :=
  ⟨fun h => ⟨m.interp e (a.lam.interp e),h⟩,hm (a.lam.interp e)⟩

theorem allCode_iff (m : Term Γ F) (a : Term (N :: Γ) N) (e : ctx Γ)
    (hm : Searches (m.interp e)) :
    (allCode m a).interp e = 0 ↔ ∀ n : ℕ, a.interp (e,n) = 0 := by
  rw [allCode,notCode_iff,exCode_iff m _ e hm,not_exists]
  exact forall_congr' fun n => (not_congr (notCode_iff a (e,n))).trans not_not

theorem searches_wk (m : Term Γ F) (e : ctx Γ) (hm : Searches (m.interp e)) (n : ℕ) :
    Searches ((m.wk (τ := N)).interp (e,n)) := by
  rw [m.interp_wk (τ := N) e n]
  exact hm

end Compile

open Compile

/-- Translation on numerical formulas; a nonnumerical binder gets the dummy value one. -/
def evalWith : {Γ : Ctx} → Term Γ F → Form Γ → Term Γ N
  | _, _, .eq a b => eqCode a b
  | _, _, .bot => .succ .zero
  | _, m, .imp p q => impCode (evalWith m p) (evalWith m q)
  | _, m, .and p q => andCode (evalWith m p) (evalWith m q)
  | _, m, .all N p => allCode m (evalWith m.wk p)
  | _, m, .ex N p => exCode m (evalWith m.wk p)
  | _, _, .all (.arr _ _) _ | _, _, .ex (.arr _ _) _ => .succ .zero

theorem evalWith_iff (m : Term Γ F) (p : Form Γ) (hp : Numerical p) (e : ctx Γ)
    (hm : Searches (m.interp e)) : (evalWith m p).interp e = 0 ↔ p.holds e := by
  induction hp with
  | eq x y => exact eqCode_iff x y e
  | bot => exact iff_of_false (Nat.succ_ne_zero 0) id
  | imp _ _ ih jh =>
    exact (impCode_iff _ _ e).trans (imp_congr (ih m e hm) (jh m e hm))
  | and _ _ ih jh =>
    exact (andCode_iff _ _ e).trans (and_congr (ih m e hm) (jh m e hm))
  | all _ ih =>
    rw [evalWith,Form.holds]
    exact (allCode_iff _ _ e hm).trans (forall_congr' fun n =>
      ih m.wk (e,n) (searches_wk m e hm n))
  | ex _ ih =>
    rw [evalWith,Form.holds]
    exact (exCode_iff _ _ e hm).trans (exists_congr fun n =>
      ih m.wk (e,n) (searches_wk m e hm n))

def realWith (m : Term Γ F) (p : Form (N :: Γ)) : Term Γ R :=
  .lam (evalWith m.wk p)

theorem realWith_iff (m : Term Γ F) (p : Form (N :: Γ)) (hp : Numerical p)
    (e : ctx Γ) (hm : Searches (m.interp e)) (n : ℕ) :
    (realWith m p).interp e n = 0 ↔ p.holds (e,n) :=
  evalWith_iff m.wk p hp (e,n) (searches_wk m e hm n)

end Idempotent_Ultrafilters.Higher.Lambda
