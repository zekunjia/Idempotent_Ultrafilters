module

public import Idempotent_Ultrafilters.FcIterationLogic
public import Idempotent_Ultrafilters.ArithmeticDegreeSuite
public import Idempotent_Ultrafilters.SatIterations

/-!
# Iteration in the degree-two combinator calculus

The matrix may contain arbitrary number quantifiers and arbitrary
finite-arity numerical symbols. Its first three slots are the argument,
the preceding binary row and the original real. The real need not be
binary, and may occur at computed indices. All remaining parameters are
held fixed. A previous-row term is formed by composition, not abstraction.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin.Row

open Chain
open Lambda.Henkin (Frame)
open Lambda.Henkin.Tables Programs PRCode.Vocabulary

variable {Γ : Ctx}

def previous : Term (N::N::R::R::Γ) R :=
  compReal (.var (.there (.there .here)))
    (.app 0 R (bin _ Primrec₂.natPair) (.var (.there .here)))

def replaceRow : Sub (N::R::R::Γ) (N::N::R::R::Γ) := by
  intro σ x
  cases x with
  | here => exact .var .here
  | there x => cases x with
    | here => exact previous
    | there x => exact .var x.there.there.there

def statement (p : Form (N::R::R::Γ)) : Form Γ :=
  let t : Term (R::R::Γ) R := .var .here
  let b : Term (R::R::Γ) R := .var (.there .here)
  let base := (lookup t.wk (.num 0) (.var .here)).iff (isZero (b.wk.atNum (.var .here)))
  let step := (lookup t.wk.wk (Term.succ (.var (.there .here))) (.var .here)).iff
    (p.subst replaceRow)
  .all R (.ex R ((bit t).and ((.all N base : Form _).and (.all N (.all N step)))))

variable {C : Chain .elementary} {p : Form (N::R::R::Γ)}

theorem realize (v : C.Framed false) [v.model.SyntaxLaws] (ht : v.model.SatAll)
    (e : Assignment C.tower Γ) (a : Elementary p) : C.Holds e (statement p) := by
  have hu : v.model.Projects := ⟨v.model.project_of_sat ht⟩
  rw [statement,holds_all]
  intro b
  obtain ⟨u,w⟩ := operation v (Assignment.cons b e) a
  obtain ⟨Y,y,base,step⟩ := u.iterate hu ht.iterations
    (A := fun z => apply C 0 N (embed C b) z = C.zero)
    (Frame.Numeric.zero (Frame.Poly.read (C := v.model) (embed C b) Frame.Poly.last))
  obtain ⟨t,bits,eq⟩ := BaireScheme.columns v y
  rw [← eq] at base step
  rw [holds_ex]
  refine ⟨t,holds_and.mpr ⟨(v.holds_bit _ _).mpr bits,holds_and.mpr ⟨?_,?_⟩⟩⟩
  · rw [holds_all]
    intro z
    rw [holds_iff,v.holds_lookup,holds_isZero]
    exact base (embed C z)
  · rw [holds_all]
    intro i
    rw [holds_all]
    intro z
    rw [holds_iff,v.holds_lookup,holds_subst]
    let f : Assignment C.tower (N::N::R::R::Γ) :=
      Assignment.cons z (Assignment.cons i (Assignment.cons t (Assignment.cons b e)))
    let x := f.eval previous
    have read (j : C.Num) : apply C 0 N (embed C x) j =
        apply C 0 N (embed C t) (v.model.pair (embed C i) j) := by
      change apply C 0 N (C.val f previous) j = _
      rw [previous,val_compReal]
      rfl
    have binary : v.model.Bits (embed C x) := fun j => by
      change v.model.LE (apply C 0 N (embed C x) j) _
      exact (congrArg (fun y => v.model.LE y (v.model.succ v.model.zero)) (read j)).mpr (bits _)
    have yes := w z x binary
    have col : (fun n => apply C 0 N (embed C x) n = C.zero) = v.model.column (embed C t) (embed C i) := by
      funext n
      exact congrArg (· = C.zero) (read n)
    erw [col] at yes
    refine (step (embed C i) (embed C z)).trans (yes.trans (Agree.form ?_ a))
    intro k j
    cases j with
    | here => rfl
    | there j => cases j with
      | here => rfl
      | there j => rfl

theorem from_tests (g : Grounded Γ) (a : Elementary p) :
    BasicProof [fcBase,fcSyntax,truthSets] (universal (statement p)) := by
  apply complete_finite
  intro C v _ prem
  apply holds_universal _ g
  exact fun e => realize v (v.holds_truthSets.mp (prem _ (by simp))) e a

theorem from_equations {H : List (Form [])} (base : BasicProof H fcBase)
    (syn : BasicProof H fcSyntax) (g : Grounded Γ) (a : Elementary p) :
    BasicProof (truthSets :: H) (universal (statement p)) := by
  have d : BasicProof [truthSets] (.imp fcSyntax (.imp fcBase (universal (statement p)))) :=
    .intro (.intro (from_tests g a))
  exact .mp (.mp (d.mono (by simp)) syn.add) base.add

/-- One finite stock of recursive equations, independent of the matrix. -/
theorem iteration :
    ∃ heads extra, let H := presentation machines heads extra
      ∀ {Γ}, Grounded Γ → ∀ {p : Form (N::R::R::Γ)}, Elementary p →
        BasicProof (truthSets :: H) (universal (statement p)) := by
  have h : ∀ p ∈ [fcBase,fcSyntax], Programs.Proves machines p := by
    simp only [List.forall_mem_cons]
    exact ⟨Programs.prove (fun _ d => d.base Calibration.trees.toWordOps),
      Programs.prove (fun _ d => d.syntaxTests Calibration.trees.toSyntaxOps),
      List.forall_mem_nil _⟩
  obtain ⟨a,b,d⟩ := common_presentation _ h
  simp only [List.forall_mem_cons] at d
  exact ⟨a,b,fun {_} g {_} h => from_equations d.1 d.2.1 g h⟩

end Idempotent_Ultrafilters.Higher.Fc.Henkin.Row
