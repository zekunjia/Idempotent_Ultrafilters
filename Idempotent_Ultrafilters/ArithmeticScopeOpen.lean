module

public import Idempotent_Ultrafilters.ArithmeticScopeReindex

/-! # Initial cylinders, dense requirements and the two signs of a read -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Scope

variable {C : Frame}

def source (C : Frame) (B : C.Real) (z : C.Num) := C.read B z = C.zero

def seed (B : C.Real) (z w : C.Num) :=
  let j := C.unary mixPr (C.right z)
  (C.left j = C.zero ∧ source C B (C.right j)) ∨
  (C.left j ≠ C.zero ∧ C.LT (C.right j) (C.len w) ∧ C.bit w (C.right j) = C.zero)

theorem seed_turn : Turn C (source C) (fun B _ => Op.initial C (seed B)) := by
  have r := DefFn.right C
  have j := (DefFn.primrec C mixPr).comp (r.comp (.left C))
  have tag := ((DefFn.left C).comp j).eq (.zero C)
  have i := r.comp j
  exact ((Turn.pure tag).and (.probe i)).or
    ((Turn.pure tag).neg.and (.pure ((i.lt ((DefFn.primrec C Word.length_pr).comp r)).and
      ((r.binary i Word.bit_pr).eq (.zero C)))))

theorem seed_up (B : C.Real) (z : C.Num) : C.Up (seed B z) := by
  intro p q e
  obtain ⟨le,v⟩ := (C.prefix_iff _ _).mp e
  exact Or.imp id (fun ⟨t,a,b⟩ => ⟨t,a.of_le le,(v _ a).symm.trans b⟩)

theorem seed_hits (B X : C.Real) (long : ∀ i, C.Hits X (fun w => C.LT i (C.len w)))
    (z : C.Num) : startOracle B z X ↔ C.Hits X (seed B z) := by
  constructor
  · rintro (e | ⟨t,a⟩)
    · exact ⟨_,C.empty_along X,Or.inl e⟩
    · obtain ⟨w,f,l⟩ := long (C.right (C.unary mixPr (C.right z)))
      exact ⟨w,f,Or.inr ⟨t,l,(f _ l).symm.trans a⟩⟩
  · rintro ⟨w,f,e | ⟨t,l,b⟩⟩
    · exact Or.inl e
    · exact Or.inr ⟨t,(f _ l).trans b⟩

def demand (C : Frame) (Y : C.Num → Prop) (i w : C.Num) : Prop :=
  C.LT i (C.len w) ∧
    C.update.needs (fun a b => Y (C.pair a b)) (C.right i) w

theorem demand_turn : Turn C (source C)
    (fun _ Y z => demand C Y (C.left z) (C.right z)) := by
  have l := DefFn.left C
  have r := DefFn.right C
  exact (Turn.pure (l.lt ((DefFn.primrec C Word.length_pr).comp r))).and
    (C.update_presented.tests (r.comp l) r)

def plus (C : Frame) (Y : C.Num → Prop) (i w : C.Num) : Prop :=
  Y (C.pair (C.cell (C.left i) (C.right i)) w)

theorem plus_turn : Turn C (source C)
    (fun _ Y z => plus C Y (C.left z) (C.right z)) := by
  have l := DefFn.left C
  have r := DefFn.right C
  exact .prev (((l.comp l).cell (r.comp l)).pair r)

theorem minus_turn : Turn C (source C)
    (fun _ Y z => C.Avoid (plus C Y (C.left z)) (C.right z)) := by
  have l := DefFn.left C
  have r := DefFn.right C
  have i := l.comp l
  unfold Avoid
  apply Turn.all
  exact (Turn.pure (((r.comp l).binary r Word.extendsB_pr).eq (.zero C))).imp
    (Turn.prev (((l.comp i).cell (r.comp i)).pair r)).neg

variable {O : C.Num → C.Num → Prop}

def requirements (C : Frame) (O : C.Num → C.Num → Prop) (i : C.Num) :=
  demand C (O (C.left i)) i

def positive (C : Frame) (O : C.Num → C.Num → Prop) (i : C.Num) :=
  plus C (O (C.succ (C.left i))) i

theorem demands_dense (u : ∀ r z, C.Up (Op.sections C O r z)) (i : C.Num) :
    C.Up (requirements C O i) ∧ C.Dense (requirements C O i) := by
  have l : C.Up (fun w => C.LT i (C.len w)) :=
    fun _ _ e a => a.of_le ((C.prefix_iff _ _).mp e).1
  have d : C.Dense (fun w => C.LT i (C.len w)) := fun w => ⟨_,C.extend_spec w i⟩
  obtain ⟨s,t⟩ := C.update.needs_dense (u (C.left i)) (C.right i)
  exact ⟨l.inter s,d.inter t l⟩

theorem positive_iff (ht : C.SatAll) (hu : C.Projects)
    {B : C.Real} (o : Binary C O) (a : C.update.lift.Rows (Op.initial C (seed B)) O)
    (u : ∀ r z, C.Up (Op.sections C O r z))
    {X : C.Real} (m : ∀ i, C.Hits X (requirements C O i)) (i : C.Num) :
    C.Hits X (positive C O i) ↔ asserts B i X := by
  have b : Numeric C [N] fun e => startOracle B e.2 X :=
    (C.mixed_numeric B X).sub_one (P := C.mixed B X) Poly.last.right
  have g : C.update.Correct O X := by
    intro r Y y
    apply Op.eval_of_needs (u r) y
    intro z
    obtain ⟨w,f,_,dw⟩ := m (C.pair r z)
    refine ⟨w,f,?_⟩
    simp only [left_pair,right_pair] at dw
    exact dw
  have long (j : C.Num) : C.Hits X (fun w => C.LT j (C.len w)) := by
    obtain ⟨w,f,l,_⟩ := m j
    exact ⟨w,f,l⟩
  have e := Op.accepts_iff (B := startOracle B) hu ht.iterations o a g b
    (seed_hits B X long) (C.inspection i)
  simp only [inspection,left_pair,right_pair] at e
  exact e.symm.trans (asserts_iff ht.iterations hu i X)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Scope
