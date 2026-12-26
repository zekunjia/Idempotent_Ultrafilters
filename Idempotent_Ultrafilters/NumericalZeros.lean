module

public import Idempotent_Ultrafilters.NumericalPure
public import Idempotent_Ultrafilters.LambdaNumber

/-! # Zero tests and conditional identities -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool} {C : Frame} {Γ Δ Θ : Ctx} {σ τ : Ty}

open Search

variable (C : Frame)

theorem arith_if_zero (p q r : Pure) (h : ∀ a, p.val a = 0 → q.val a = r.val a)
    (x : ℕ → C.Num) (hx : C.calc x p = C.zero) : C.calc x q = C.calc x r := by
  have e := C.arith (ppick p q r) r (fun a => by
    rw [eval_pick]
    split
    · exact h a ‹_›
    · rfl) x
  have d := C.arith (ppick .zero q r) q (fun a => by rw [eval_pick]; rfl) x
  simp only [ppick,Carrier.calc,hx] at e d
  exact d.symm.trans e

theorem max_zero (C : Frame indexed) (x y : C.Num) :
    C.binary Primrec.nat_max x y = C.zero ↔ x = C.zero ∧ y = C.zero := by
  cases indexed with
  | false => exact (C.localRules rfl).maxZero x y C.zero C.zero
  | true =>
    constructor
    · intro hx
      let p := Pure.bin Primrec.nat_max (.var 0) (.var 1)
      exact ⟨C.arith_if_zero p (.var 0) .zero
        (fun a => show max (a 0) (a 1) = 0 → a 0 = 0 by omega) (args2 x y) hx,
        C.arith_if_zero p (.var 1) .zero
        (fun a => show max (a 0) (a 1) = 0 → a 1 = 0 by omega) (args2 x y) hx⟩
    · rintro ⟨rfl,rfl⟩
      exact C.binary_numeral Primrec.nat_max 0 0

theorem min_one (C : Frame indexed) (x : C.Num) :
    C.unary (Primrec.nat_min.comp Primrec.id (Primrec.const 1)) x = C.zero ↔ x = C.zero := by
  cases indexed with
  | false => exact (C.localRules rfl).minOne x C.zero C.zero C.zero
  | true =>
    let t := Pure.prim (Primrec.nat_min.comp Primrec.id (Primrec.const 1)) (.var 0)
    constructor
    · exact C.arith_if_zero t (.var 0) .zero
        (fun a => show min (a 0) 1 = 0 → a 0 = 0 by omega) (fun _ => x)
    · rintro rfl
      exact C.unary_numeral (Primrec.nat_min.comp Primrec.id (Primrec.const 1)) 0

theorem bar_zero (C : Frame indexed) (x : C.Num) :
    C.unary (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id) x = C.zero ↔ x ≠ C.zero := by
  cases indexed with
  | false => exact (C.localRules rfl).barZero x C.zero C.zero C.zero
  | true =>
    let t := Pure.prim (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id) (.var 0)
    constructor
    · rintro hz rfl
      have q : C.calc (fun _ => C.zero) t = C.succ C.zero :=
        C.unary_numeral (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id) 0
      exact C.succ_ne_zero _ (q.symm.trans hz)
    · intro ne
      have e := C.arith t (pdiff (.succ .zero) (pmin (.var 0) (.succ .zero)))
        (fun a => show 1 - a 0 = 1 - min (a 0) 1 by omega) (fun _ => x)
      apply e.trans
      change C.binary Primrec.nat_sub (C.succ C.zero)
        (C.binary Primrec.nat_min x (C.succ C.zero)) = C.zero
      rw [C.positive x ne]
      exact C.binary_numeral Primrec.nat_sub 1 1

theorem arith_if_nonzero (p q r : Pure) (h : ∀ a, p.val a ≠ 0 → q.val a = r.val a)
    (x : ℕ → C.Num) (hx : C.calc x p ≠ C.zero) : C.calc x q = C.calc x r := by
  let b := Pure.prim (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id) p
  refine C.arith_if_zero b q r (fun a e => h a ?_) x ((C.bar_zero _).mpr hx)
  change 1 - p.val a = 0 at e
  omega

theorem eq_zero (C : Frame indexed) (x y : C.Num) :
    C.binary Primrec.nat_sub x y = C.zero ∧ C.binary Primrec.nat_sub y x = C.zero ↔ x = y := by
  cases indexed with
  | false => exact (C.localRules rfl).eqZero x y C.zero C.zero
  | true =>
    rw [← C.max_zero]
    let p := Pure.bin Primrec.nat_max (pdiff (.var 0) (.var 1)) (pdiff (.var 1) (.var 0))
    constructor
    · exact C.arith_if_zero p (.var 0) (.var 1)
        (fun a => show max (a 0 - a 1) (a 1 - a 0) = 0 → a 0 = a 1 by omega) (args2 x y)
    · rintro rfl
      exact C.arith1 p .zero (fun a => show max (a - a) (a - a) = 0 by omega) x

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
