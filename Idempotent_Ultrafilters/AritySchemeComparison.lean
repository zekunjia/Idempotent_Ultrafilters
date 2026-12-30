module

public import Idempotent_Ultrafilters.ArityCompileResults
public import Idempotent_Ultrafilters.ArithmeticMinimalPresentation
import all Idempotent_Ultrafilters.ArityCompileTransfer

/-! # Arithmetic disagreement with numerical programs of arbitrary arity

Only the parameter assignment is extended by the temporary unary
programs. The tested input is still bound after the parameters and
the conclusion contains the original matrix.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

open Henkin PRCode

variable {Γ : Ctx} {p : Form (R::Γ)}

namespace Henkin.VectorArithmetic

open PRCode.Vocabulary

theorem numerical {Δ : Ctx} {q : Form Δ} (h : VectorArithmetic q) : Numerical q := by
  induction h with
  | eq => exact .eq _ _
  | bot => exact .bot
  | imp _ _ i j => exact .imp i j
  | and _ _ i j => exact .and i j
  | all _ i => exact .all i
  | ex _ i => exact .ex i

theorem binary_witness {q : Form (N::Γ)} (h : VectorArithmetic q)
    (s : Strict.SmallCtx Γ) (m : Var Γ F) :
    (∃ t : Term Γ R, Strict.Fit t ∧ Strict.Derive [Strict.present (Search.searches m)]
      ((Strict.present (Minimal.matrix q)).inst t)) ∧
    (∃ t : Term Γ R, SK.Fit t ∧ SK.Derive [SK.present (Search.searches m)]
      ((SK.present (Minimal.matrix q)).inst t)) :=
  ⟨Strict.binary_witness s m h.numerical,SK.binary_witness m h.numerical⟩

theorem schemes {q : Form (N::Γ)} (h : VectorArithmetic q)
    (s : Strict.SmallCtx Γ) (u : Var Γ F) :
    Strict.Derive [Strict.present (free (.var u))] (Strict.present (binaryCA q)) ∧
    Strict.Derive [Strict.present (free (.var u))] (Strict.present (inductionScheme q)) ∧
    SK.Derive [SK.present (free (.var u))] (SK.present (binaryCA q)) ∧
    SK.Derive [SK.present (free (.var u))] (SK.present (inductionScheme q)) :=
  ⟨Strict.binary s u h.numerical,Strict.induction s u h.numerical,
    SK.compile (binary_derivation labels_tree.toCore u h.numerical),
    SK.compile (induction_derivation labels_tree.toCore u h.numerical)⟩

theorem disagreement_derivation (hp : VectorArithmetic p) (u : Var Γ F) :
    Bare [] ((close (.imp (free (.var u)) (disagreement (.var u) p))).expand language) := by
  obtain ⟨S,h⟩ := (Arity.factor hp).exists
  obtain ⟨Δ,ρ,d⟩ := Arity.available S Γ
  obtain ⟨q,hq,eq⟩ := h (d.lift (σ := R))
  rw [close_expand]
  apply generalize_all
  apply (allLogic .recursion).complete
  intro (C : Chain .recursion) e _
  rw [PRCode.language,Form.expand,Chain.holds_imp,expanded_free labels_tree.toCore,
    expanded_disagreement labels_tree.toCore]
  intro hu
  let _ : C.Selects := Chain.selects (u := u) (Chain.holds_and.mp hu).1
  have a := hq.cover (ReadEnv.input (e.pull (Subst.expand language ρ))) language
  obtain ⟨x,b,ne⟩ := a.disagree hu C.zero
  have same := (Arity.extend_pull e ρ (repr C x) q).trans (eq C _)
  exact mismatch_of e u _ b fun bad => ne (bad.trans same.symm)

end Henkin.VectorArithmetic

theorem Strict.vector_arithmetic (s : SmallCtx Γ) (hp : VectorArithmetic p) (u : Var Γ F) :
    Derive [] (present (close (.imp (free (.var u)) (disagreement (.var u) p)))) :=
  normalize (Low.conserve (by simp) (by simp)
    ((Low.close_local s (p := .imp (free (.var u)) (disagreement (.var u) p))
      ⟨Low.free_local _,Low.disagreement_local _ hp.localForm⟩).expand language)
    (hp.disagreement_derivation u))

theorem SK.vector_arithmetic (hp : VectorArithmetic p) (u : Var Γ F) :
    Derive [] (present (close (.imp (free (.var u)) (disagreement (.var u) p)))) :=
  compile (hp.disagreement_derivation u)

namespace Strict

theorem vector_comparison :
    Derive [] (present searchSentence) ∧
    (∀ {Δ : Ctx}, SmallCtx Δ → ∀ {q : Form (R::Δ)}, VectorArithmetic q →
      ∀ u : Var Δ F, Derive [] (present (close (.imp (free (.var u))
        (disagreement (.var u) q))))) ∧
    (∀ n, Derive [] (present (treeSentence n))) ∧
    (¬ Derive [] (present (consequence truthSets))) ∧
    Derive [present truthSets] (present boundedTreeUniform) ∧
    Derive [] (present codedQueries) :=
  ⟨comparison.1,fun {_} s {_} => vector_arithmetic s,comparison.2.2⟩

end Strict

namespace SK

theorem vector_comparison :
    Derive [] (present searchSentence) ∧
    (∀ {Δ : Ctx} {q : Form (R::Δ)}, VectorArithmetic q →
      ∀ u : Var Δ F, Derive [] (present (close (.imp (free (.var u))
        (disagreement (.var u) q))))) ∧
    (∀ n, Derive [] (present (treeSentence n))) ∧
    (¬ Derive [] (present (consequence truthSets))) ∧
    Derive [present truthSets] (present boundedTreeUniform) ∧
    Derive [] (present codedQueries) :=
  ⟨comparison.1,vector_arithmetic,comparison.2.2⟩

end SK

end Idempotent_Ultrafilters.Higher.Lambda
