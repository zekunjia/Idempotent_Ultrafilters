module

public import Idempotent_Ultrafilters.LambdaLabelFrame

/-! # Removing the first step of a finite-tree address -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.TreeCode

open PRCode.Vocabulary
noncomputable section

open FixedTree

variable {C : Chain .recursion}

def step (C : Chain .recursion) := (labels.carrier C).binary child_pr
def first (C : Chain .recursion) := (labels.carrier C).unary head_pr
def rest (C : Chain .recursion) := (labels.carrier C).unary tail_pr

theorem split_root (C : Chain .recursion) (i : C.Num) :
    first C (step C C.zero i) = i ∧ rest C (step C C.zero i) = C.zero := by
  rw [first,rest,step,label_head,label_rest,(labels.implements C).as_child labels_tree]
  exact C.programs_arithmetic.path_root i

theorem split_next (C : Chain .recursion) (p i : C.Num) (hp : p ≠ C.zero) :
    first C (step C p i) = first C p ∧ rest C (step C p i) = step C (rest C p) i := by
  unfold first rest step
  rw [label_head,label_rest,(labels.implements C).as_child labels_tree]
  exact C.programs_arithmetic.path_next hp i

theorem step_ne (C : Chain .recursion) (p i : C.Num) : step C p i ≠ C.zero := by
  rw [step,(labels.implements C).as_child labels_tree,C.programs.child_eq]
  exact C.succ_ne_zero _

def Accept (C : Chain .recursion) (X : Elem C R) (v : C.Num) :=
  ∃ j, C.labelsFrame.LT j ((labels.carrier C).unary size_pr v) ∧ C.labelsFrame.Along ((labels.carrier C).binary entry_pr v j) X

/-- The unrolled evaluator, with arbitrary numerical labels. -/
def Eval (C : Chain .recursion) (X : Elem C R) (c : C.Num → C.Num) : ℕ → C.Num → Prop
  | 0, z => Accept C X (c z)
  | k+1, z => (c z = C.zero ∧ ∃ i, Eval C X c k (step C z i)) ∨
      (c z ≠ C.zero ∧ ∀ i, Eval C X c k (step C z i))

theorem subtree {X : Elem C R} {c d : C.Num → C.Num} {i : C.Num}
    (h : ∀ z, z ≠ C.zero → first C z = i → c z = d (rest C z))
    (k : ℕ) {z : C.Num} (hz : z ≠ C.zero) (hi : first C z = i) :
    Eval C X c k z ↔ Eval C X d k (rest C z) := by
  induction k generalizing z with
  | zero => rw [Eval,Eval,h z hz hi]
  | succ k ih =>
    have child (j : C.Num) :
        Eval C X c k (step C z j) ↔ Eval C X d k (step C (rest C z) j) := by
      obtain ⟨a,b⟩ := split_next C z j hz
      rw [ih (step_ne C z j) (a.trans hi),b]
    rw [Eval,Eval,h z hz hi]
    exact or_congr (and_congr Iff.rfl (exists_congr child))
      (and_congr Iff.rfl (forall_congr' child))

theorem subtree_root {X : Elem C R} {c d : C.Num → C.Num} {i : C.Num}
    (h : ∀ z, z ≠ C.zero → first C z = i → c z = d (rest C z)) (k : ℕ) :
    Eval C X c k (step C C.zero i) ↔ Eval C X d k C.zero := by
  obtain ⟨a,b⟩ := split_root C i
  exact (subtree (X := X) h k (step_ne C C.zero i) a).trans (by rw [b])

end
end Idempotent_Ultrafilters.Higher.Lambda.Henkin.TreeCode
