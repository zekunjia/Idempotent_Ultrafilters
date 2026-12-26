module

public import Idempotent_Ultrafilters.LambdaRegister
public import Idempotent_Ultrafilters.InternalTruth

/-!
# Running arithmetic templates in the term model

A template is a finite standard expression, but its arguments and all
quantified variables range over the entire numerical sort of the chain.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}


variable (C : Frame indexed)

def simpleValue : Internal.Truth.Term → C.Num → C.Num
  | .arg, z => z
  | .num k, _ => C.numeral k
  | .add a b, z => C.binary Primrec.nat_add (simpleValue a z) (simpleValue b z)
  | .mul a b, z => C.binary Primrec.nat_mul (simpleValue a z) (simpleValue b z)
  | .pair a b, z => C.pair (simpleValue a z) (simpleValue b z)
  | .left a, z => C.left (simpleValue a z)
  | .right a, z => C.right (simpleValue a z)

def value (t : Internal.Truth.Term) (z : C.Num) :=
  if indexed then C.unary t.primrec z else C.simpleValue t z

@[simp] theorem value_arg (z : C.Num) : C.value .arg z = z := by
  cases indexed with
  | false => rfl
  | true => exact C.unary_id z

@[simp] theorem value_num (k : ℕ) (z : C.Num) :
    C.value (.num k) z = C.numeral k := by
  cases indexed with
  | false => rfl
  | true => exact C.unary_const k z

@[simp] theorem value_add (a b : Internal.Truth.Term) (z : C.Num) :
    C.value (.add a b) z = C.binary Primrec.nat_add (C.value a z) (C.value b z) := by
  cases indexed with
  | false => rfl
  | true => exact C.binary_comp Primrec.nat_add a.primrec b.primrec z

@[simp] theorem value_mul (a b : Internal.Truth.Term) (z : C.Num) :
    C.value (.mul a b) z = C.binary Primrec.nat_mul (C.value a z) (C.value b z) := by
  cases indexed with
  | false => rfl
  | true => exact C.binary_comp Primrec.nat_mul a.primrec b.primrec z

@[simp] theorem value_pair (a b : Internal.Truth.Term) (z : C.Num) :
    C.value (.pair a b) z = C.pair (C.value a z) (C.value b z) := by
  cases indexed with
  | false => rfl
  | true => exact C.binary_comp Primrec₂.natPair a.primrec b.primrec z

@[simp] theorem value_left (a : Internal.Truth.Term) (z : C.Num) :
    C.value (.left a) z = C.left (C.value a z) := by
  cases indexed with
  | false => rfl
  | true => exact C.unary_comp (Primrec.fst.comp Primrec.unpair) a.primrec z

@[simp] theorem value_right (a : Internal.Truth.Term) (z : C.Num) :
    C.value (.right a) z = C.right (C.value a z) := by
  cases indexed with
  | false => rfl
  | true => exact C.unary_comp (Primrec.snd.comp Primrec.unpair) a.primrec z

theorem value_numeral (C : Frame) (t : Internal.Truth.Term) (k : ℕ) :
    C.value t (C.numeral k) = C.numeral (t.val k) := C.unary_numeral t.primrec k

def run (B Y : C.Num → Prop) : Internal.Truth.Expr → C.Num → Prop
  | .eq t u, n => C.value t n = C.value u n
  | .lt t u, n => C.LT (C.value t n) (C.value u n)
  | .probe t, n => B (C.value t n)
  | .switched t, n => B (C.value t n) ↔ C.left (C.value t n) = C.zero
  | .prev t, n => Y (C.value t n)
  | .neg p, n => ¬ run B Y p n
  | .conj p q, n => run B Y p n ∧ run B Y q n
  | .ex p, n => ∃ i, run B Y p (C.pair n i)
  | .atArg t p, n => run B Y p (C.value t n)

theorem run_subst (B Y : C.Num → Prop) (p q : Internal.Truth.Expr) (n : C.Num) :
    C.run B Y (p.subst q) n ↔ C.run B (C.run B Y q) p n := by
  induction p generalizing n <;> simp_all [Internal.Truth.Expr.subst, run]


variable {C : Frame indexed} {Γ : Ctx}

theorem Numeric.sub_last {P : Args C Γ → C.Num → Prop}
    (d : Numeric C (N::Γ) fun e => P e.1 e.2)
    {f : Args C Γ → C.Num} (a : Poly C Γ f) :
    Numeric C Γ (fun e => P e (f e)) := by
  apply d.pre (Δ := Γ) (fun e => (e, f e))
  intro σ v
  cases v with
  | zero => exact a
  | succ v => exact .var v

theorem Numeric.wk_before {P : Args C Γ → C.Num → Prop}
    (d : Numeric C (N::Γ) fun e => P e.1 e.2) {τ : Ty} :
    Numeric C (N::τ::Γ) (fun e => P e.1.1 e.2) := by
  apply d.pre (Δ := N::τ::Γ) (fun e => (e.1.1, e.2))
  intro σ v
  cases v with
  | zero => exact .var .zero
  | succ v => exact .var v.succ.succ


theorem Poly.atValue (t : Internal.Truth.Term) {f : Args C Γ → C.Num} (a : Poly C Γ f) :
    Poly C Γ (fun e => C.value t (f e)) := by
  induction t with
  | arg => simp only [value_arg]; exact a
  | num k => simp only [value_num]; exact .const _
  | add _ _ u v => simp only [value_add]; exact u.binary Primrec.nat_add v
  | mul _ _ u v => simp only [value_mul]; exact u.binary Primrec.nat_mul v
  | pair _ _ u v => simp only [value_pair]; exact u.pair v
  | left _ u => simp only [value_left]; exact u.left
  | right _ u => simp only [value_right]; exact u.right

theorem run_test (hu : C.Projects) {B Y : Args C Γ → C.Num → Prop}
    (b : Numeric C (N::Γ) fun e => B e.1 e.2)
    (y : Numeric C (N::Γ) fun e => Y e.1 e.2)
    (p : Internal.Truth.Expr) {f : Args C Γ → C.Num} (a : Poly C Γ f) :
    Numeric C Γ fun e => C.run (B e) (Y e) p (f e) := by
  induction p generalizing Γ with
  | eq t s => exact Numeric.eq (a.atValue t) (a.atValue s)
  | lt t s => exact (a.atValue t).lt (a.atValue s)
  | probe t => exact b.sub_last (a.atValue t)
  | switched t =>
    exact (b.sub_last (a.atValue t)).iff (Numeric.zero (a.atValue t).left)
  | prev t => exact y.sub_last (a.atValue t)
  | neg _ ih => exact (ih b y a).neg
  | conj _ _ ih jh => exact (ih b y a).and (jh b y a)
  | ex p ih =>
    apply Numeric.ex hu (Γ := Γ) (fun e i => C.run (B e) (Y e) p (C.pair (f e) i))
    exact ih (Γ := N::Γ) (B := fun e => B e.1) (Y := fun e => Y e.1)
      b.wk_before y.wk_before (a.wk.pair Poly.last)
  | atArg t _ ih => exact ih b y (a.atValue t)

theorem run_numeric (hu : C.Projects) {B Y : C.Num → Prop}
    (b : Numeric C [N] fun e => B e.2) (y : Numeric C [N] fun e => Y e.2)
    (p : Internal.Truth.Expr) : Numeric C [N] fun e => C.run B Y p e.2 :=
  run_test hu (Γ := [N]) (B := fun _ => B) (Y := fun _ => Y)
    (b.sub_one (P := B) Poly.last) (y.sub_one (P := Y) Poly.last) p Poly.last


end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
