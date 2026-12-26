module

public import Idempotent_Ultrafilters.ArithmeticDegreeLogic
public import Idempotent_Ultrafilters.FcTrackedConclusion

/-! # Fixed elementary matrices with numerical parameters of any arity -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace BaireScheme

open Chain
open Lambda.Henkin (Frame)

open Ty
variable {C : Chain .elementary} {v : C.Framed false} {k : ℕ}
  {f : C.Num → Elem C R → Elem C (low k)}

theorem fixed (u : v.model.Projects) (e : Assignment C.tower Γ) {p : Form (N::R::Γ)}
    (a : Elementary p) : C.Holds e (statement p) := by
  choose n hn using embed_surjective C N
  choose r hr using embed_surjective C R
  let env : C.Num → Elem C R → Assignment C.tower (N::R::Γ) :=
    fun i X => Assignment.cons (n i) (Assignment.cons (r X) e)
  have ok : Reads v env := by
    intro j x
    cases x with
    | here =>
      exact (Frame.Readable.fixed (C := v.model) (x := fun i => i) Frame.Poly.last).congr
        fun i _ => (hn i).symm
    | there x =>
      cases x with
      | here =>
        intro b _ y hy
        apply (hy.lookup u).congr
        intro i X
        exact congrArg (fun z => apply C 0 N z (y i X)) (hr X).symm
      | there z => exact constant_access u (embed C (e z))
  refine realize v e ?_ ((ok.formula u a).baire u)
  intro i x
  apply Agree.form _ a
  refine Agree.cons ?_ (hn _).symm
  intro j y
  cases y with
  | here => exact (hr _).symm
  | there => rfl

open SmallSearch Lambda.Henkin.Tables

def projection : Form [] :=
  .all R (represents (.ex N (lookup (.var (.there (.there .here))) (.var (.there .here)) (.var .here))))

theorem projects (a : C.Holds C.emptyAssignment projection) (w : C.Framed false) :
    w.model.Projects := by
  rw [projection,holds_all] at a
  constructor
  intro f
  obtain ⟨x,rfl⟩ := w.reals f
  obtain ⟨g,hg⟩ := holds_ex.mp (a x)
  refine ⟨embed C g,?_⟩
  intro i
  obtain ⟨j,rfl⟩ := w.numbers i
  have h := holds_all.mp hg j
  rw [holds_iff,holds_next,holds_ex] at h
  erw [w.numbers.exists]
  refine Iff.trans ?_ (h.trans ?_)
  · rw [isZero,holds_eq]
    rfl
  · exact exists_congr fun i => w.holds_lookup _ _ _

end BaireScheme

end Idempotent_Ultrafilters.Higher.Fc.Henkin
