module

public import Idempotent_Ultrafilters.LambdaCompileCases
public import Idempotent_Ultrafilters.LambdaCompilePrefix

/-! # Numerical and single-coordinate atoms in the finite-tree language -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.TreeCode

open PRCode.Vocabulary
noncomputable section

open FixedTree
open PRCode (history)

theorem accept_singleton (C : Chain .recursion) (X : Elem C R) (p : C.Num) :
    Accept C X ((labels.carrier C).binary child_pr p C.zero) ↔ C.labelsFrame.Along p X := by
  have a := C.programs_arithmetic
  have l (j : C.Num) :
      C.programs.Lt j (C.programs.length history (C.programs.push history p C.programs.zero)) ↔
        j = C.zero := by
    rw [a.history_lists.length_push a trivial,a.history_lists.length_zero a,
      a.lt_succ_iff,a.le_zero_iff]
    rfl
  have e : C.programs.read history (C.programs.push history p C.programs.zero) C.programs.zero = p := by
    rw [C.programs.read_eq,C.programs.skip_zero,a.history_lists.head_push trivial]
  unfold Accept
  rw [label_entry,label_size,(labels.implements C).as_child labels_tree]
  change (∃ j, C.labelsFrame.LT j (C.programs.length history
    (C.programs.push history p C.programs.zero)) ∧ C.labelsFrame.Along
      (C.programs.read history (C.programs.push history p C.programs.zero) j) X) ↔ _
  simp only [lt_program,l,exists_eq_left]
  exact (congrArg (fun w => C.labelsFrame.Along w X) e).to_iff

theorem reject_empty (C : Chain .recursion) (X : Elem C R) : ¬ Accept C X C.zero := by
  rintro ⟨j,hj,_⟩
  have a := C.programs_arithmetic
  have z : (labels.carrier C).unary size_pr C.zero = C.zero := by
    rw [label_size]
    exact a.history_lists.length_zero a
  rw [z] at hj
  exact hj (C.labelsFrame.zero_le _)

variable {Γ : Ctx} {f g : NumFn Γ}

theorem Scalar.eq (x : Scalar Γ f) (y : Scalar Γ g) :
    ∃ t : NumFn Γ, Scalar Γ t ∧ ∀ C a, t C a = C.zero ↔ f C a = g C a := by
  refine ⟨_,(x.binary Primrec.nat_sub y).binary Primrec.nat_max
    (y.binary Primrec.nat_sub x),fun C a => ?_⟩
  exact (C.labelsFrame.max_zero _ _).trans (C.labelsFrame.eq_zero _ _)

theorem Scalar.bar (x : Scalar Γ f) :
    ∃ t : NumFn Γ, Scalar Γ t ∧ ∀ C a, t C a = C.zero ↔ f C a ≠ C.zero :=
  ⟨_,x.unary (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id),fun C _ => C.labelsFrame.bar_zero _⟩

theorem Code.gated (a : Scalar Γ f) (b : Scalar Γ g) :
    Code Γ 0 fun C v X => f C v = C.zero ∧ C.labelsFrame.Along (g C v) X := by
  refine ⟨_,(a.ite (b.binary child_pr Scalar.zero) Scalar.zero).wk,fun C v X _ => ?_⟩
  rw [Eval]
  split
  · next h =>
    simp only [h,true_and]
    exact accept_singleton C X _
  · next h => simp only [h,false_and,reject_empty]

theorem Code.atom (a : Scalar Γ f) : Code Γ 0 fun C v _ => f C v = C.zero :=
  (Code.gated a Scalar.zero).congr fun C _ X _ =>
    and_iff_left (C.labelsFrame.empty_along X)

theorem Code.atBit (a : Scalar Γ f) {t : NumFn (N::Γ)} (b : Scalar (N::Γ) t)
    (P : (C : Chain .recursion) → Args C Γ → C.Num → Prop)
    (p : ∀ C v j, t C (v,j) = C.zero ↔ P C v (C.labelsFrame.bit j (f C v))) :
    Code Γ 1 fun C v X => P C v (apply C X (f C v)) := by
  obtain ⟨_,lt,e⟩ := ((Scalar.last.unary Word.length_pr).binary Primrec.nat_sub a.wk).bar
  refine (Code.gated (lt.binary Primrec.nat_max b) Scalar.last).ex.congr ?_
  intro C v X hx
  have eq (j : C.Num) := (C.labelsFrame.max_zero _ _).trans (and_congr (e C (v,j)) (p C v j))
  constructor
  · rintro ⟨j,d,al⟩
    obtain ⟨h,r⟩ := (eq j).mp d
    rw [show apply C X (f C v) = _ from al _ h]
    exact r
  · intro z
    obtain ⟨j,d,al⟩ := exists_prefix hx (C.succ (f C v))
    have h : C.labelsFrame.LT (f C v) (C.labelsFrame.len j) := d.symm ▸ C.labelsFrame.lt_succ _
    refine ⟨j,(eq j).mpr ⟨h,?_⟩,al⟩
    exact (congrArg (P C v) (al _ h)).mp z

end
end Idempotent_Ultrafilters.Higher.Lambda.Henkin.TreeCode
