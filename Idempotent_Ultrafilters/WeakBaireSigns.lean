module

public import Idempotent_Ultrafilters.WeakBaireRequests

/-! # Signs of the satisfaction test in a weak frame

Every point meeting the requests evaluates both signs correctly.
Only the syntax and domain laws, not an indexed transfer principle,
are used to identify the limit with the satisfaction query.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

variable {C : Frame false}

def source (C : Frame false) (B : C.Real) (z : C.Num) := C.read B z = C.zero

def seed (B : C.Real) (z w : C.Num) :=
  let j := C.unary mixPr (C.right z)
  (C.left j = C.zero ∧ source C B (C.right j)) ∨
  (C.left j ≠ C.zero ∧ C.LT (C.right j) (C.len w) ∧ C.bit w (C.right j) = C.zero)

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

def demand (C : Frame false) (Y : C.Num → Prop) (i w : C.Num) : Prop :=
  C.LT i (C.len w) ∧
    C.update.requests (fun a b => Y (C.pair a b)) (C.right i) w

def plus (C : Frame false) (Y : C.Num → Prop) (i w : C.Num) : Prop :=
  Y (C.pair (C.cell (C.left i) (C.right i)) w)

variable {O : C.Num → C.Num → Prop}

def requirements (C : Frame false) (O : C.Num → C.Num → Prop) (i : C.Num) :=
  demand C (O (C.left i)) i

def positive (C : Frame false) (O : C.Num → C.Num → Prop) (i : C.Num) :=
  plus C (O (C.succ (C.left i))) i

theorem demands_dense (u : ∀ r z, C.Up (Op.sections C O r z)) (i : C.Num) :
    C.Up (requirements C O i) ∧ C.Dense (requirements C O i) := by
  have l : C.Up (fun w => C.LT i (C.len w)) :=
    fun _ _ e a => a.of_le ((C.prefix_iff _ _).mp e).1
  have d : C.Dense (fun w => C.LT i (C.len w)) := fun w => ⟨_,C.extend_spec w i⟩
  obtain ⟨s,t⟩ := C.update.requests_dense (u (C.left i)) (C.right i)
  exact ⟨l.inter s,d.inter t l⟩

theorem positive_iff [C.SyntaxLaws] [C.DomainLaws] (ht : C.SatAll) (hu : C.Projects)
    {B : C.Real} (o : Binary C O) (a : C.update.lift.Rows (Op.initial C (seed B)) O)
    (u : ∀ r z, C.Up (Op.sections C O r z))
    {X : C.Real} (m : ∀ i, C.Hits X (requirements C O i)) (i : C.Num) :
    C.Hits X (positive C O i) ↔ asserts B i X := by
  have b : Numeric C [N] fun e => startOracle B e.2 X :=
    (C.mixed_numeric B X).sub_one (P := C.mixed B X) Poly.last.right
  have g : C.update.Correct O X := by
    intro r Y y
    apply Op.eval_of_requests (u r) y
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


end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
