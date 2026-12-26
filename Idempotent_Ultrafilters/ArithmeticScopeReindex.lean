module

public import Idempotent_Ultrafilters.ArithmeticScopeDecision

/-!
# Reindexing one compositional table at arbitrary internal stages

The address depends only on the two iteration templates, a final test
and the primitive recursive stage selector. Neither the oracle nor any
particular satisfaction class is hardwired into it.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Scope

open Internal

variable {C : Frame}

def location (p q t : Truth.Expr) (r : ℕ → ℕ) (z : ℕ) :=
  let k := transform t (numbers p q (r z))
  Nat.pair k (SatLang.clip k (SatLang.write 0 0 z))

theorem location_pr (p q t : Truth.Expr) {r : ℕ → ℕ} (hr : Primrec r) :
    Primrec (location p q t r) :=
  let u := (transform_pr t).comp ((numbers_pr p q).comp hr)
  Primrec₂.natPair.comp u (SatLang.clip_pr.comp u
    (writePr.comp (Primrec.const (Nat.pair 0 0)) Primrec.id))

theorem location_code (p q t : Truth.Expr) {r : ℕ → ℕ} (hr : Primrec r) (z : C.Num) :
    C.unary (location_pr p q t hr) z =
      let k := C.unary (transform_pr t) (C.unary (numbers_pr p q) (C.unary hr z))
      C.pair k (C.trim k (C.single z)) := by
  have v := Computes.var C (fun _ => z) 0
  have x := Computes.zero C (fun _ => z)
  have k := ((v.unary hr).unary (numbers_pr p q)).unary (transform_pr t)
  exact ((v.unary (location_pr p q t hr)).eq
    (k.binary (k.binary (x.put x v) SatLang.clip_pr) Primrec₂.natPair)).valid fun _ => rfl

theorem Turn.lookup {ι : Type} {A : ι → C.Num → Prop}
    {P : ι → (C.Num → Prop) → C.Num → Prop} (d : Turn C A P)
    (p q : Truth.Expr) {r : ℕ → ℕ} (hr : Primrec r) :
    ∃ f : ℕ → ℕ, ∃ hf : Primrec f, ∀ (i : ι) (T : C.Real) (Y : C.Num → C.Num → Prop),
      C.Projects → C.Clauses (A i) T → Binary C Y →
      (∀ z, Y C.zero z ↔ C.run (A i) (A i) q z) →
      (∀ j z, Y (C.succ j) z ↔ C.run (A i) (Y j) p z) →
      ∀ z, C.read T (C.unary hf z) = C.zero ↔ P i (Y (C.unary hr z)) z := by
  obtain ⟨t,e⟩ := d
  refine ⟨_,location_pr p q t hr,fun i T Y hu h y a b z => ?_⟩
  rw [location_code p q t hr z]
  exact ((transform_eval h t (numbers_correct hu h p q y a b _)).named_iff z).trans (e i _ z)

/-- Combine three unary lookups by a numerical tag. -/
theorem combine {f g j : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) (hj : Primrec j) :
    ∃ a : ℕ → ℕ, ∃ ha : Primrec a, ∀ (D : Frame) (z : D.Num),
      D.unary ha (D.pair D.zero z) = D.unary hf z ∧
      D.unary ha (D.pair (D.numeral 1) z) = D.unary hg z ∧
      D.unary ha (D.pair (D.numeral 2) z) = D.unary hj z := by
  have l := Primrec.fst.comp Primrec.unpair
  have r := Primrec.snd.comp Primrec.unpair
  let t := Primrec.ite (Primrec.eq.comp l (Primrec.const 0)) (hf.comp r)
    (Primrec.ite (Primrec.eq.comp l (Primrec.const 1)) (hg.comp r) (hj.comp r))
  refine ⟨_,t,fun D z => ?_⟩
  have v := Computes.var D (fun _ => z) 0
  have a (i : ℕ) := ((Computes.num D (fun _ => z) i).binary v Primrec₂.natPair).unary t
  refine ⟨((a 0).eq (v.unary hf)).valid ?_,((a 1).eq (v.unary hg)).valid ?_,
    ((a 2).eq (v.unary hj)).valid ?_⟩ <;> intro x <;> simp

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Scope
