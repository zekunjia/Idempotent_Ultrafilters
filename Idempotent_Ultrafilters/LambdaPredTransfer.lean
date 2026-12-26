module

public import Idempotent_Ultrafilters.NumericalZeros

/-!
# Transfer of universal quantifier-free numerical statements

A zero-valued term represents truth. Boolean combinations of primitive
recursive tests can therefore be lifted by the universal equation schema,
including at nonstandard elements of a deciding chain.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

namespace RelFormula

def holds (C : Frame) (x : ℕ → C.Num) : RelFormula → Prop
  | .eq a b => C.calc x a = C.calc x b
  | .neg p => ¬ p.holds C x
  | .and p q => p.holds C x ∧ q.holds C x
  | .or p q => p.holds C x ∨ q.holds C x
  | .imp p q => p.holds C x → q.holds C x
  | .iff p q => p.holds C x ↔ q.holds C x

def flip (p : Pure) := Pure.prim (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id) p
def meet (p q : Pure) := Pure.bin Primrec.nat_max p q
def implies (p q : Pure) := flip (meet p (flip q))

def indicator : RelFormula → Pure
  | .eq a b => meet (.bin Primrec.nat_sub a b) (.bin Primrec.nat_sub b a)
  | .neg p => flip p.indicator
  | .and p q => meet p.indicator q.indicator
  | .or p q => flip (meet (flip p.indicator) (flip q.indicator))
  | .imp p q => implies p.indicator q.indicator
  | .iff p q => meet (implies p.indicator q.indicator) (implies q.indicator p.indicator)

private theorem flip_val (x : ℕ → ℕ) (p : Pure) :
    (flip p).val x = 0 ↔ ¬ p.val x = 0 := by
  change 1 - p.val x = 0 ↔ _
  omega

private theorem meet_val (x : ℕ → ℕ) (p q : Pure) :
    (meet p q).val x = 0 ↔ p.val x = 0 ∧ q.val x = 0 := by
  change max (p.val x) (q.val x) = 0 ↔ _
  omega

private theorem flip_calc (C : Frame) (x : ℕ → C.Num) (p : Pure) :
    C.calc x (flip p) = C.zero ↔ ¬ C.calc x p = C.zero :=
  C.bar_zero _

private theorem meet_calc (C : Frame) (x : ℕ → C.Num) (p q : Pure) :
    C.calc x (meet p q) = C.zero ↔ C.calc x p = C.zero ∧ C.calc x q = C.zero :=
  C.max_zero _ _

theorem indicator_val (φ : RelFormula) (x : ℕ → ℕ) : φ.indicator.val x = 0 ↔ φ.val x := by
  induction φ with
  | eq a b =>
    change max (a.val x - b.val x) (b.val x - a.val x) = 0 ↔ a.val x = b.val x
    omega
  | neg _ ih => rw [indicator,flip_val,ih,val]
  | and _ _ ih jh => rw [indicator,meet_val,ih,jh,val]
  | or _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh =>
    simp only [indicator,implies,meet_val,flip_val,ih,jh,val]
    tauto

theorem indicator_calc (φ : RelFormula) (C : Frame) (x : ℕ → C.Num) :
    C.calc x φ.indicator = C.zero ↔ φ.holds C x := by
  induction φ with
  | eq a b =>
    rw [indicator,meet_calc]
    exact C.eq_zero (C.calc x a) (C.calc x b)
  | neg _ ih => rw [indicator,flip_calc,ih,holds]
  | and _ _ ih jh => rw [indicator,meet_calc,ih,jh,holds]
  | or _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh =>
    simp only [indicator,implies,meet_calc,flip_calc,ih,jh,holds]
    tauto

theorem transfer (φ : RelFormula) (h : ∀ x, φ.val x) (C : Frame) (y : ℕ → C.Num) :
    φ.holds C y :=
  (φ.indicator_calc C y).mp (C.arith φ.indicator .zero
    (fun x => (φ.indicator_val x).mpr (h x)) y)

theorem transfer1 (φ : RelFormula) (h : ∀ x, φ.val (fun _ => x)) (C : Frame) (a : C.Num) :
    φ.holds C (fun _ => a) :=
  (φ.indicator_calc C _).mp (C.arith1 φ.indicator .zero
    (fun x => (φ.indicator_val _).mpr (h x)) a)

theorem transfer2 (φ : RelFormula) (h : ∀ x y, φ.val (Frame.args2 x y)) (C : Frame)
    (a b : C.Num) : φ.holds C (Frame.args2 a b) :=
  (φ.indicator_calc C _).mp (C.arith2 φ.indicator .zero
    (fun x y => (φ.indicator_val _).mpr (h x y)) a b)

theorem transfer3 (φ : RelFormula) (h : ∀ x y z, φ.val (Frame.args3 x y z)) (C : Frame)
    (a b c : C.Num) : φ.holds C (Frame.args3 a b c) :=
  (φ.indicator_calc C _).mp (C.arith3 φ.indicator .zero
    (fun x y z => (φ.indicator_val _).mpr (h x y z)) a b c)

end RelFormula

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
