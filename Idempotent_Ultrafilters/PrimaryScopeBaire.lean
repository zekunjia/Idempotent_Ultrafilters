module

public import Idempotent_Ultrafilters.PrimaryExtraBlocks

/-!
# Oracle normal forms with two unrestricted numerical streams

Move the distinguished input into the first column of the parameter. After
normalization, a numerical expression reading the combined parameter is
converted back by the two projections in the term grammar. Neither encoding
introduces a number quantifier or a new free variable.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Primary

def bundle (X B : ℕ → ℕ) (i : ℕ) :=
  if i.unpair.1 = 0 then X i.unpair.2 else B i.unpair.2

namespace Term

def merge : Term → Term
  | zero => zero
  | succ t => succ t.merge
  | arg i => arg i
  | input t => param (pair zero t.merge)
  | param t => param (pair zero.succ t.merge)
  | pair t s => pair t.merge s.merge
  | iter t s n => iter t.merge s.merge n.merge

theorem eval_merge (t : Term) (X B : ℕ → ℕ) (v : List ℕ) :
    t.merge.eval (fun _ => true) (bundle X B) v = t.baire X B v := by
  induction t generalizing v <;>
    simp only [merge, eval, baire, *, bundle, Nat.unpair_pair, ite_eq_left, ite_false,
      Nat.succ_ne_zero]

theorem merge_rename (t : Term) (σ : ℕ → ℕ) :
    (t.rename σ).merge = t.merge.rename σ := by
  induction t generalizing σ <;> simp only [merge, rename, *]

theorem baire_project (r : Bool) (t : Term) (X B : ℕ → ℕ) (v : List ℕ) :
    (t.project r).baire X B v =
      if r then (t.baire X B v).unpair.2 else (t.baire X B v).unpair.1 := by
  have e : (t.project r).merge = t.merge.project r := by
    simp only [project, row, probe, ifZero, eqCode, both, sub, merge, merge_rename]
  rw [← eval_merge, e, eval_project, eval_merge]

theorem baire_ifZero (t a b : Term) (X B : ℕ → ℕ) (v : List ℕ) :
    (t.ifZero a b).baire X B v =
      if t.baire X B v = 0 then a.baire X B v else b.baire X B v := by
  have e : (t.ifZero a b).merge = t.merge.ifZero a.merge b.merge := by
    simp only [ifZero, merge, merge_rename]
  rw [← eval_merge, e, eval_ifZero, eval_merge, eval_merge, eval_merge]

def restore : Term → Term
  | zero => zero
  | succ t => succ t.restore
  | arg i => arg i
  | input _ => zero
  | param t => ifZero (t.restore.project false)
      (input (t.restore.project true)) (param (t.restore.project true))
  | pair t s => pair t.restore s.restore
  | iter t s n => iter t.restore s.restore n.restore

theorem baire_restore (t : Term) (X B : ℕ → ℕ) (v : List ℕ) :
    t.restore.baire X B v = t.eval (fun _ => true) (bundle X B) v := by
  induction t generalizing v <;>
    simp only [restore, baire_ifZero, baire_project, baire, eval, *, Bool.false_eq_true,
      ite_false, ite_true] <;> rfl

end Term

namespace Formula

def baire : Formula → Ultrafilter ℕ → (ℕ → ℕ) → (ℕ → ℕ) → List ℕ → Prop
  | .equal a b, _, X, B, v => a.baire X B v = b.baire X B v
  | .ask t, U, X, B, v => {i | t.baire X B (i :: v) = 0} ∈ U
  | .neg f, U, X, B, v => ¬ f.baire U X B v
  | .conj f g, U, X, B, v => f.baire U X B v ∧ g.baire U X B v
  | .ex f, U, X, B, v => ∃ i, f.baire U X B (i :: v)

theorem baire_digit (f : Formula) (U : Ultrafilter ℕ) (x : ℕ → Bool)
    (B : ℕ → ℕ) (v : List ℕ) :
    f.baire U (Term.digit ∘ x) B v ↔ f.eval U x B v := by
  induction f generalizing v <;>
    simp only [baire, eval, Term.baire_digit, *, support, Term.query, decide_eq_true_eq]

def merge : Formula → Formula
  | .equal a b => .equal a.merge b.merge
  | .ask t => .ask t.merge
  | .neg f => .neg f.merge
  | .conj f g => .conj f.merge g.merge
  | .ex f => .ex f.merge

theorem quantifiers_merge (f : Formula) : f.merge.quantifiers = f.quantifiers := by
  induction f <;> simp only [merge, quantifiers, *]

theorem eval_merge (f : Formula) (U : Ultrafilter ℕ) (X B : ℕ → ℕ) (v : List ℕ) :
    f.merge.eval U (fun _ => true) (bundle X B) v ↔ f.baire U X B v := by
  induction f generalizing v <;>
    simp only [merge, baire, eval, Term.eval_merge, *, support, Term.query, decide_eq_true_eq]

theorem baire_one_query (f : Formula) (h : f.quantifiers = []) :
    ∃ t : Term, (∀ X B v, t.baire X B v = 0 ∨ t.baire X B v = 1) ∧
      ∀ U X B v, f.baire U X B v ↔ {i | t.baire X B (i :: v) = 0} ∈ U := by
  obtain ⟨t,hb,he⟩ := f.merge.one_query (f.quantifiers_merge.trans h)
  refine ⟨t.restore, fun X B v => ?_, fun U X B v => ?_⟩
  · rw [Term.baire_restore]
    exact hb _ _ _
  · rw [← eval_merge f, he]
    simp only [Term.baire_restore, support, Term.query, decide_eq_true_eq]

theorem baire_prenex (f : Formula) :
    ∃ t : Term, ∀ U X B v, f.baire U X B v ↔ QEval f.quantifiers
      (fun w => {i | t.baire X B (i :: (w.reverse ++ v)) = 0} ∈ U) := by
  refine ⟨f.merge.matrix.restore, fun U X B v => ?_⟩
  rw [← eval_merge f, prenex, quantifiers_merge]
  simp only [Term.baire_restore, support, Term.query, decide_eq_true_eq]

theorem baire_sigma_blocks (f : Formula) :
    ∃ t : Term, ∀ U X B v, f.baire U X B v ↔
      (quantify (sigmaPrefix f.quantifiers) (.ask t)).baire U X B v := by
  obtain ⟨t,ht⟩ := f.merge.sigma_blocks
  refine ⟨t.restore, fun U X B v => ?_⟩
  rw [← eval_merge f, ht, quantifiers_merge]
  suffices ∀ qs v, (quantify qs (.ask t)).eval U (fun _ => true) (bundle X B) v ↔
      (quantify qs (.ask t.restore)).baire U X B v from this _ _
  intro qs
  induction qs with
  | nil => simp only [quantify, eval, baire, Term.baire_restore, support, Term.query,
      decide_eq_true_eq, implies_true]
  | cons b qs ih => cases b <;> simp only [quantify, all, baire, eval, ih, implies_true]

end Formula

end Idempotent_Ultrafilters.Primary
