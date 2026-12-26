module

public import Idempotent_Ultrafilters.FcFree

/-! # Admissible structural and equational rules -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

open Ty Term

variable {rules : ArithmeticRules}

variable {Γ : Ctx} {H L : List (Form Γ)} {p q : Form Γ}
  {t s : Ty} {a b c : Term Γ t}

theorem under {p : Form Γ} (h : H ⊆ L) : (p::H) ⊆ (p::L) :=
  List.cons_subset_cons _ h

theorem raised (h : H ⊆ L) (t : Ty) : up H t ⊆ up L t :=
  List.map_subset _ h

theorem Proof.mono {full : Bool} (d : Proof full H p rules) (i : H ⊆ L) : Proof full L p rules := by
  induction d with
  | hyp h => exact .hyp (i h)
  | intro _ ih => exact .intro (ih (under i))
  | mp _ _ ih jh => exact .mp (ih i) (jh i)
  | classical _ ih => exact .classical (ih (under i))
  | conj _ _ ih jh => exact .conj (ih i) (jh i)
  | left _ ih => exact .left (ih i)
  | right _ ih => exact .right (ih i)
  | gen _ ih => exact .gen (ih (raised i _))
  | spec x _ ih => exact .spec x (ih i)
  | witness x _ ih => exact .witness x (ih i)
  | obtain _ _ ih jh => exact .obtain (ih i) (jh (under (raised i _)))
  | refl x => exact .refl x
  | replace p _ _ ih jh => exact .replace p (ih i) (jh i)
  | ext _ ih => exact .ext (ih i)
  | defining he => exact .defining he
  | nonzero x => exact .nonzero x
  | injective x y => exact .injective x y
  | induction p h _ _ ih jh => exact .induction p h (ih i) (jh (under (raised i _)))
  | ac p h => exact .ac p h

theorem Proof.add {full : Bool} (d : Proof full H p rules) {q : Form Γ} :
    Proof full (q::H) p rules := d.mono (List.subset_cons_of_subset _ (List.Subset.refl _))

theorem first : Proof false (p::H) p rules := .hyp (List.mem_cons_self ..)

theorem explode (d : Proof false H .bot rules) : Proof false H p rules := .classical d.add

theorem split (p : Form Γ) (yes : Proof false (p::H) q rules) (no : Proof false (p.neg::H) q rules) :
    Proof false H q rules := by
  apply Proof.classical
  have hp : Proof false (q.neg::H) p.neg rules :=
    .intro (.mp (Proof.add first) (.mp ((Proof.intro yes).add.add) first))
  exact .mp first (.mp (Proof.intro no).add hp)

theorem Term.drop_wk (a : Term Γ t) (x : Term Γ s) :
    a.wk.subst (plug x) = a := by
  induction a with
  | app n t f y ih jh =>
    change Term.app n t (f.wk.subst (plug x)) (y.wk.subst (plug x)) = _
    rw [ih,jh]
  | _ => rfl

theorem Proof.sym {full : Bool} (d : Proof full H (.eq a b) rules) : Proof full H (.eq b a) rules := by
  have h := Proof.replace (Form.eq (.var .here) a.wk) d
  change Proof full H (.eq a (a.wk.subst (plug a))) rules →
    Proof full H (.eq b (a.wk.subst (plug b))) rules at h
  rw [Term.drop_wk,Term.drop_wk] at h
  exact h (.refl _)

theorem Proof.trans {full : Bool} (d : Proof full H (.eq a b) rules) (g : Proof full H (.eq b c) rules) :
    Proof full H (.eq a c) rules := by
  have h := Proof.replace (Form.eq a.wk (.var .here)) g
  change Proof full H (.eq (a.wk.subst (plug b)) b) rules →
    Proof full H (.eq (a.wk.subst (plug c)) c) rules at h
  rw [Term.drop_wk,Term.drop_wk] at h
  exact h d

theorem Proof.arg {full : Bool} {n : ℕ} {x y : Term Γ (low n)}
    (h : Proof full H (.eq x y) rules) (f : Term Γ (arr n t)) :
    Proof full H (.eq (app n t f x) (app n t f y)) rules := by
  have g := Proof.replace (Form.eq (app n t f x).wk (app n t f.wk (.var .here))) h
  change Proof full H (.eq ((app n t f x).wk.subst (plug x)) (app n t (f.wk.subst (plug x)) x)) rules →
    Proof full H (.eq ((app n t f x).wk.subst (plug y)) (app n t (f.wk.subst (plug y)) y)) rules at g
  rw [Term.drop_wk,Term.drop_wk,Term.drop_wk,Term.drop_wk] at g
  exact g (.refl _)

theorem Proof.fn {full : Bool} {n : ℕ} {f g : Term Γ (arr n t)}
    (h : Proof full H (.eq f g) rules) (x : Term Γ (low n)) :
    Proof full H (.eq (app n t f x) (app n t g x)) rules := by
  have d := Proof.replace (Form.eq (app n t f x).wk (app n t (.var .here) x.wk)) h
  change Proof full H (.eq ((app n t f x).wk.subst (plug f)) (app n t f (x.wk.subst (plug f)))) rules →
    Proof full H (.eq ((app n t f x).wk.subst (plug g)) (app n t g (x.wk.subst (plug g)))) rules at d
  rw [Term.drop_wk,Term.drop_wk,Term.drop_wk,Term.drop_wk] at d
  exact d (.refl _)

end Idempotent_Ultrafilters.Higher.Fc
