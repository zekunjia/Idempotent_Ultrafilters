module

public import Idempotent_Ultrafilters.FcIterationTerms

/-! # Arithmetic formulas as operations on the zero set of a binary row -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin.Row

open Chain Ty
open Lambda.Henkin (Frame)
open Lambda.Henkin.Frame.Scope

variable {Γ : Ctx} {C : Chain .elementary} {v : C.Framed false} {k : ℕ}

def Reads (v : C.Framed false) (e : C.Num → Elem C R → Assignment C.tower Γ) :=
  ∀ {j} (x : Var Γ (low j)), Exact v j (fun i X => embed C (e i X x))

variable {e : C.Num → Elem C R → Assignment C.tower Γ}

theorem Reads.term (d : Reads v e) {t : Term Γ (low k)}
    (a : Numeric t) : Exact v k (fun i X => C.val (e i X) t) := by
  induction a with
  | var j => exact d j
  | num n => exact const (C.numeral n)
  | @prim j f p => exact const (C.val C.emptyAssignment (.prim j f p))
  | app _ _ ih jh =>
    exact ih (fun i => i) Frame.Poly.last _ jh

theorem Reads.more (d : Reads v e) {r : C.Num → Thread C.tower N}
    (hr : ∀ n, embed C (r n) = n) :
    Reads v (Γ := N::Γ) fun i X => Assignment.cons (r (v.model.right i)) (e (v.model.left i) X) := by
  intro j x
  cases x with
  | here =>
    exact (ComputesTerm.base (C := v.model) (v := v.model.right) Frame.Poly.last.right).congr
      fun i _ => (hr (v.model.right i)).symm
  | there x => exact (d x).pull (a := v.model.left) Frame.Poly.last.left

theorem Reads.formula (a : Reads v e) {p : Form Γ} (h : Elementary p) :
    ComputesRow v.model (fun i X => C.Holds (e i X) p) := by
  induction h with
  | eq f g =>
    have x := a.term f
    have y := a.term g
    rw [Exact] at x y
    exact (x.equal y).congr fun _ _ => holds_eq.symm
  | bot =>
    have f := ComputesRow.fixed (C := v.model) (f := fun _ => v.model.zero)
      (g := fun _ => v.model.zero) (.const _) (.const _)
    exact f.neg.congr fun _ _ => iff_of_false (fun d => d rfl) holds_bot
  | imp _ _ ih jh => exact ((ih a).imp (jh a)).congr fun _ _ => holds_imp.symm
  | and _ _ ih jh => exact ((ih a).both (jh a)).congr fun _ _ => holds_and.symm
  | @ex _ q b ih =>
    choose r hr using embed_surjective C N
    refine (ComputesRow.ex (P := fun n X j => C.Holds (Assignment.cons (r j) (e n X)) q)
      (ih (a.more hr))).congr ?_
    intro n X
    erw [holds_ex, (embed_surjective C N).exists]
    exact exists_congr fun i => replug (e n X) b (hr _)
  | @all _ q b ih =>
    choose r hr using embed_surjective C N
    refine (ComputesRow.all (P := fun n X j => C.Holds (Assignment.cons (r j) (e n X)) q)
      (ih (a.more hr))).congr ?_
    intro n X
    erw [holds_all, (embed_surjective C N).forall]
    exact forall_congr' fun i => replug (e n X) b (hr _)

/-- The witnesses can be read at any representatives of the input and the
number, and at every value of the fixed parameters. -/
theorem operation (v : C.Framed false) (a : Assignment C.tower Γ)
    {p : Form (N::R::Γ)} (h : Elementary p) :
    ∃ u : Frame.Op v.model, ∀ (i : Thread C.tower N) (x : Thread C.tower R),
      v.model.Bits (embed C x) →
      (u.eval (fun n => apply C 0 N (embed C x) n = C.zero) (embed C i) ↔
        C.Holds (Assignment.cons i (Assignment.cons x a)) p) := by
  choose n hn using embed_surjective C N
  choose r hr using embed_surjective C R
  let env : C.Num → Elem C R → Assignment C.tower (N::R::Γ) :=
    fun i X => Assignment.cons (n i) (Assignment.cons (r X) a)
  have ok : Reads v env := by
    intro j x
    cases x with
    | here =>
      exact (ComputesTerm.base (C := v.model) (v := fun i => i) Frame.Poly.last).congr
        fun i _ => (hn i).symm
    | there x =>
      cases x with
      | here =>
        intro b _ y hy
        apply hy.read.congr
        intro i X
        exact congrArg (fun z => apply C 0 N z (y i X)) (hr X).symm
      | there z => exact const (embed C (a z))
  obtain ⟨u,b⟩ := ok.formula h
  refine ⟨u,fun i x hx => (b _ hx _).trans (Agree.form ?_ h)⟩
  refine Agree.cons ?_ (hn _)
  intro j y
  cases y with
  | here => exact hr _
  | there => rfl

end Idempotent_Ultrafilters.Higher.Fc.Henkin.Row
