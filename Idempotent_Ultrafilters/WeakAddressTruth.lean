module

public import Idempotent_Ultrafilters.WeakAddress

/-! # Satisfaction, validity and single queries after changing address notation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

variable {C : Frame false} {d : Weak C}

namespace Address

variable (a : Address d)

def satAt (T : C.Real) (p s : C.Num) :=
  C.read T (a.pair p (C.trim p s)) = C.zero

/-- The formula syntax and finite assignments retain their fixed primitive
recursive codes. Only the address joining the two is changed. -/
def Clauses (A : C.Num → Prop) (T : C.Real) : Prop :=
    (∀ t u s, a.satAt T (C.pair (C.numeral 0) (C.pair t u)) s ↔ C.tv s t = C.tv s u) ∧
    (∀ t u s, a.satAt T (C.pair (C.numeral 1) (C.pair t u)) s ↔ C.LT (C.tv s t) (C.tv s u)) ∧
    (∀ k t s, k = C.numeral 2 ∨ C.LE (C.numeral 6) k →
      (a.satAt T (C.pair k t) s ↔ A (C.tv s t))) ∧
    (∀ p s, a.satAt T (C.pair (C.numeral 3) p) s ↔ ¬ a.satAt T p s) ∧
    (∀ p q s, a.satAt T (C.pair (C.numeral 4) (C.pair p q)) s ↔
      a.satAt T p s ∧ a.satAt T q s) ∧
    (∀ i p s, a.satAt T (C.pair (C.numeral 5) (C.pair i p)) s ↔
      ∃ m, a.satAt T p (C.put s i m))

def SatAll : Prop := ∀ B : C.Real, ∃ T, C.Bits T ∧ a.Clauses (source C B) T

def Valid (i : C.Num) := C.trim (a.left i) (a.right i) = a.right i

def asserts (B : C.Real) (i : C.Num) (X : C.Real) :=
  ∃ T, C.Bits T ∧ a.Clauses (C.mixed B X) T ∧ a.satAt T (a.left i) (a.right i)

theorem valid (i : C.Num) : a.Valid i ↔ C.Valid (d.M.unary a.decode i) := by
  simp only [Valid,Frame.Valid,decode_eq,left_pair,right_pair]

variable {a} {T Y : C.Real}

theorem Correspond.atCode (e : a.Correspond T Y) (p s : C.Num) :
    a.satAt Y p s ↔ C.satAt T p s := by
  rw [satAt,Frame.satAt,column,e]

theorem Correspond.clauses (e : a.Correspond T Y) (A : C.Num → Prop) :
    a.Clauses A Y ↔ C.Clauses A T := by
  unfold Clauses
  simp only [e.atCode,clauses_iff]

variable (a)

theorem truth : a.SatAll ↔ C.SatAll := by
  constructor
  · intro h B
    obtain ⟨Y,b,c⟩ := h B
    obtain ⟨T,e⟩ := a.backward Y
    exact ⟨T,e.bits.mpr b,(e.clauses _).mp c⟩
  intro h B
  obtain ⟨T,b,c⟩ := h B
  obtain ⟨Y,e⟩ := a.forward T
  exact ⟨Y,e.bits.mp b,(e.clauses _).mpr c⟩

theorem query (B : C.Real) (i : C.Num) (X : C.Real) :
    a.asserts B i X ↔ Frame.asserts B (d.M.unary a.decode i) X := by
  simp only [asserts,Frame.asserts,decode_eq,left_pair,right_pair]
  constructor
  · rintro ⟨Y,b,c,u⟩
    obtain ⟨T,e⟩ := a.backward Y
    exact ⟨T,e.bits.mpr b,(e.clauses _).mp c,(e.atCode _ _).mp u⟩
  rintro ⟨T,b,c,u⟩
  obtain ⟨Y,e⟩ := a.forward T
  exact ⟨Y,e.bits.mp b,(e.clauses _).mpr c,(e.atCode _ _).mpr u⟩

end Address

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
