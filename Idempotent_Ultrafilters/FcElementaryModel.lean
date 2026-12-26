module

public import Idempotent_Ultrafilters.FcElementaryCoding
public import Idempotent_Ultrafilters.FcRealOps

/-!
# Arithmetic comprehension in elementary combinator models

Closed assumptions can be used with parameters from arbitrary stages.
Definability inside the numerical sort allows number quantifiers, real
parameters, and any other low-arity parameters in the same context.
No identification of this sort with the standard numbers is needed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin.Chain

open SmallSearch

variable {rules : ArithmeticRules} {C : Chain rules} {Γ : Ctx}

def emptySub : Sub [] Γ := fun v => nomatch v

theorem holds_closed (e : Assignment C.tower Γ) {p : Form []}
    (h : C.Holds C.emptyAssignment p) : C.Holds e (p.subst emptySub) := by
  rw [holds_subst]
  convert h using 1
  funext t v
  cases v

def BinaryReal (C : Chain rules) (x : Elem C R) : Prop :=
  ∀ i, apply C 0 N x i = C.zero ∨ apply C 0 N x i = C.numeral 1

theorem holds_binaryReal (e : Assignment C.tower Γ) (t : Term Γ R) :
    C.Holds e (SmallSearch.binary t) ↔ C.BinaryReal (C.val e t) := by
  rw [SmallSearch.binary,holds_all,BinaryReal,(embed_surjective C N).forall]
  apply forall_congr'
  intro i
  rw [holds_or,isZero,holds_eq,holds_eq,atIndex,Term.atNum]
  erw [val_app,val_wk]
  rfl

theorem holds_next (e : Assignment C.tower Γ) (x : Thread C.tower R)
    (i : Thread C.tower N) (p : Form (N::Γ)) :
    C.Holds (Assignment.cons i (Assignment.cons x e)) (next p) ↔
      C.Holds (Assignment.cons i e) p := by
  rw [next,holds_subst]
  apply Iff.of_eq
  apply congrArg (fun w : Assignment C.tower (N::Γ) => C.Holds w p)
  funext t v
  cases v <;> rfl

theorem holds_comprehension (e : Assignment C.tower Γ) (p : Form (N::Γ)) :
    C.Holds e (comprehension p) ↔
      ∃ x : Elem C R, C.BinaryReal x ∧
        ∀ i : Thread C.tower N, apply C 0 N x (embed C i) = C.zero ↔
          C.Holds (Assignment.cons i e) p := by
  rw [comprehension,holds_ex,(embed_surjective C R).exists]
  apply exists_congr
  intro x
  rw [holds_and,holds_binaryReal,shows,holds_all]
  apply and_congr Iff.rfl
  apply forall_congr'
  intro i
  rw [holds_iff,holds_next,isZero,holds_eq]
  rfl

theorem bar_zero (C : Chain .elementary) (x : C.Num) :
    C.unary (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id) x = C.zero ↔
      x ≠ C.zero := by
  obtain ⟨v,rfl⟩ := embed_surjective C N x
  let a : Assignment C.tower [N] := Assignment.cons v C.emptyAssignment
  let i : Term [N] N := .var .here
  have d := proof (C := C) (e := a) (flip_iff (H := []) i) (by simp)
  rw [holds_iff,holds_neg,isZero,isZero,holds_eq,holds_eq] at d
  exact d

def Defines (C : Chain rules) (P : C.Num → Prop) : Prop :=
  ∃ Γ, ∃ e : Assignment C.tower Γ, ∃ p : Form (N::Γ), Elementary p ∧
    ∀ i : Thread C.tower N, C.Holds (Assignment.cons i e) p ↔ P (embed C i)

structure ElementaryBase (C : Chain .elementary) : Prop where
  laws : C.Holds C.emptyAssignment elementaryLaws
  truth : C.Holds C.emptyAssignment truthSets

namespace ElementaryBase

variable {C : Chain .elementary} (h : C.ElementaryBase)

include h

theorem comprehend (e : Assignment C.tower Γ) {p : Form (N::Γ)} (hp : Elementary p) :
    ∃ x : Elem C R, C.BinaryReal x ∧
      ∀ i : Thread C.tower N, apply C 0 N x (embed C i) = C.zero ↔
        C.Holds (Assignment.cons i e) p := by
  have d : BasicProof [elementaryLaws,tables] (comprehension p) :=
    elementary_comprehension first (Proof.add first) hp
  apply (holds_comprehension e p).mp
  apply proof d
  intro q hq
  rcases List.mem_cons.mp hq with rfl | m
  · exact holds_closed e h.laws
  obtain rfl := List.mem_singleton.mp m
  exact holds_closed e h.truth

theorem represent {P : C.Num → Prop} (d : C.Defines P) :
    ∃ x : Elem C R, C.BinaryReal x ∧ ∀ i, apply C 0 N x i = C.zero ↔ P i := by
  obtain ⟨_,e,p,hp,eq⟩ := d
  obtain ⟨x,b,hx⟩ := h.comprehend e hp
  exact ⟨x,b,(embed_surjective C N).forall.mpr fun i => (hx i).trans (eq i)⟩

theorem induct {P : C.Num → Prop} (d : C.Defines P)
    (hz : P C.zero) (hs : ∀ i, P i → P (C.succ i)) : ∀ i, P i := by
  obtain ⟨x,_,hx⟩ := h.represent d
  exact fun i => (hx i).mp (C.real_induction x ((hx _).mpr hz)
    (fun j hj => (hx _).mpr (hs j ((hx _).mp hj))) i)

end ElementaryBase

end Idempotent_Ultrafilters.Higher.Fc.Henkin.Chain
