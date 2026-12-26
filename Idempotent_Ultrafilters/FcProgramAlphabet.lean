module

public import Idempotent_Ultrafilters.FcProgramLibrary
public import Idempotent_Ultrafilters.FcFiniteTestsCore

/-! # Restrict named operations to the finite alphabet of the tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Programs

open PRCode (Vocabulary)
open Lambda.Henkin (FiniteTest Carrier)

def symbols : Lambda.Pure → List Head
  | .zero | .var _ => []
  | .succ p => symbols p
  | .prim h p => .unary h :: symbols p
  | .bin h p q => .binary h :: (symbols p ++ symbols q)

def mentioned : FiniteTest → List Head
  | .eq a b => symbols a ++ symbols b
  | .neg p => mentioned p
  | .and p q | .or p q | .imp p q | .iff p q => mentioned p ++ mentioned q

def alphabet (L : List FiniteTest) := L.flatMap mentioned

variable {A : Type} {U : Ops A} {V : Vocabulary} {heads : List Head}

def Checked (V : Vocabulary) (U : Ops A) (heads : List Head) :=
  ∀ r : Line, Allowed heads r → ∀ x, lhs U r.2 x = rhs V U r.2 x

def Ops.rewire (U W : Ops A) : Ops A := { U with unary := W.unary, binary := W.binary }

noncomputable def selected (V : Vocabulary) (U : Ops A) : Ops A :=
  { U with
    unary := fun h i => U.app (V.oneCode h) (PRCode.v1 i)
    binary := fun h i j => U.app (V.twoCode h) (PRCode.v2 i j) }

theorem Checked.valid (a : Checked V U heads) : Valid V (selected V U) := by
  intro n r x
  cases r with
  | unary | binary => rfl
  | zero n => exact a ⟨_,.zero n⟩ (.inl trivial) x
  | succ => exact a ⟨_,.succ⟩ (.inl trivial) x
  | get i => exact a ⟨_,.get i⟩ (.inl trivial) x
  | comp p g => exact a ⟨_,.comp p g⟩ (.inl trivial) x
  | start p g => exact a ⟨_,.start p g⟩ (.inl trivial) x
  | step p g => exact a ⟨_,.step p g⟩ (.inl trivial) x

def replace (C : Carrier) (U : Ops C.Num) : Carrier :=
  { C with zero := U.zero, succ := U.succ, unary := U.unary, binary := U.binary }

variable (C : Carrier) {W : Ops C.Num}

theorem Checked.implements (a : Checked V W heads) :
    V.Implements (replace C (selected V W)) (Valid.model a.valid) where
  zero := rfl
  succ := rfl
  unary _ := rfl
  binary _ := rfl

theorem Checked.term (a : Checked V W heads) (x : ℕ → C.Num) (p : Lambda.Pure)
    (hp : symbols p ⊆ heads) :
    (replace C W).calc x p = (replace C (selected V W)).calc x p := by
  induction p with
  | zero | var => rfl
  | succ p ih => exact congrArg W.succ (ih hp)
  | prim h p ih =>
    simp only [symbols,List.cons_subset] at hp
    simp only [Carrier.calc,ih hp.2]
    exact a (.unary h : Head).line (.inr (List.mem_map_of_mem hp.1)) (PRCode.v1 _)
  | bin h p q ih jh =>
    simp only [symbols,List.cons_subset,List.append_subset] at hp
    simp only [Carrier.calc,ih hp.2.1,jh hp.2.2]
    exact a (.binary h : Head).line (.inr (List.mem_map_of_mem hp.1)) (PRCode.v2 _ _)

theorem Checked.values (a : Checked V W heads) (x : ℕ → C.Num) (p : FiniteTest)
    (hp : mentioned p ⊆ heads) :
    FiniteTest.holds (replace C W) x p ↔ FiniteTest.holds (replace C (selected V W)) x p := by
  unfold FiniteTest.holds
  induction p with
  | eq p q =>
    simp only [mentioned,List.append_subset] at hp
    simp only [FiniteTest.withValues,a.term C x p hp.1,a.term C x q hp.2]
    rfl
  | neg p ih => exact not_congr (ih hp)
  | and _ _ ih jh | or _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh =>
    simp only [mentioned,List.append_subset] at hp
    simp only [FiniteTest.withValues,ih hp.1,jh hp.2]

theorem Checked.transfer {L : List FiniteTest} (a : Checked V W (alphabet L))
    (ar : (Valid.model a.valid).Arithmetic)
    (b : ∀ {D : Carrier} {M : PRCode.Model D.Num}, V.Implements D M → M.Arithmetic →
      ∀ t ∈ L, FiniteTest.Valid D t) : ∀ t ∈ L, FiniteTest.Valid (replace C W) t := by
  intro t ht i j k l
  exact (a.values C _ t (fun _ e => List.mem_flatMap.mpr ⟨t,ht,e⟩)).mpr
    (b (a.implements C) ar t ht i j k l)

end Idempotent_Ultrafilters.Higher.Fc.Programs
