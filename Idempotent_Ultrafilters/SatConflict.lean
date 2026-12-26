module

public import Idempotent_Ultrafilters.SatOpCheck
public import Idempotent_Ultrafilters.SatEquivalence
public import Idempotent_Ultrafilters.NumericalSatProjection
public import Idempotent_Ultrafilters.LambdaOpenClash

/-! # Disagreement for the satisfaction predicate, even when global truth fails -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

open Internal

variable {indexed : Bool} {C : Frame indexed} {u : C.Functional}

/-- The local argument does not presuppose closure under projection. -/
def Opposes (C : Frame indexed) (u : C.Functional) : Prop :=
  ∀ x y : C.Real, ∀ k,
    (∀ i, C.binary Primrec.nat_sub i k ≠ C.zero → (C.read x i = C.zero ↔ C.read y i ≠ C.zero)) →
      (C.answer u x = C.zero ↔ C.answer u y ≠ C.zero)

variable [C.SyntaxLaws] [C.Odd]

/-- It is enough to have satisfaction tables for joined oracles whose
second component belongs to the filter. One of two opposite components
must belong, and negation corrects the complemented case. -/
theorem Opposes.oracles (hu : C.Opposes u)
    (B : C.Real) (h : ∀ X, C.Bits X → C.answer u X = C.zero → C.HasSat (C.mixed B X)) :
    C.NamedOracles := by
  intro a
  let t := C.unary SatLang.var_pr C.zero
  have test : Numeric C [N] fun e => C.read a e.2 = C.zero :=
    Numeric.zero (Poly.read a Poly.last)
  obtain ⟨X,b,x⟩ := Numeric.bits (P := fun i => C.read a i = C.zero) test
  let z := C.unary SatLang.succ_pr (C.binary SatLang.add_pr t t)
  let p := C.pair (C.numeral 2) z
  have key (Y T : C.Real) (d : C.Clauses (C.mixed B Y) T) (s : C.Num) :
      C.satAt T p s ↔ C.read Y (C.tv s t) = C.zero := by
    apply (d.pred _ z s (.inl rfl)).trans
    simp only [z,tv_succ,tv_add,mixed_odd]
  have v (s : C.Num) : C.tv s t = C.rd s C.zero := C.tv_var s _
  by_cases m : C.answer u X = C.zero
  · obtain ⟨T,_,d⟩ := h X b m
    exact ⟨_,T,p,d,fun s => (key _ _ d s).trans (by rw [v,x])⟩
  obtain ⟨Y,c,y⟩ := Numeric.bits (P := fun i => C.read a i ≠ C.zero) test.neg
  have opp := hu X Y C.zero fun i _ => (x i).trans ((not_congr (y i)).trans not_not).symm
  have my : C.answer u Y = C.zero := Classical.byContradiction fun ne => m (opp.mpr ne)
  obtain ⟨T,_,d⟩ := h Y c my
  refine ⟨_,T,C.pair (C.numeral 3) p,d,fun s => ?_⟩
  exact (d.neg p s).trans (by rw [key _ _ d,v,y,not_ne_iff])

theorem Opposes.conflict [C.DomainLaws] (hu : C.Opposes u)
    (B : C.Real) (n : C.Num) :
    ∃ X : C.Real, C.Bits X ∧ ¬ (C.answer u X = C.zero ↔ asserts B n X) := by
  by_contra bad
  have d (X : C.Real) (b : C.Bits X) (a : C.answer u X = C.zero) :
      C.HasSat (C.mixed B X) := by
    have h : C.answer u X = C.zero ↔ asserts B n X :=
      Classical.byContradiction fun e => bad ⟨X,b,e⟩
    obtain ⟨T,k,s,_⟩ := h.mp a
    exact ⟨T,k,s⟩
  have oracles := hu.oracles B d
  have free : C.Free u := ⟨⟨C.project_of_tests oracles⟩,hu⟩
  exact bad ((asserts_approx oracles.iterations free.toProjects B).disagree free n)

theorem sat_conflict [C.DomainLaws] (hu : C.Free u) (B : C.Real) (n : C.Num) :
    ∃ X : C.Real, C.Bits X ∧ ¬ (C.answer u X = C.zero ↔ asserts B n X) :=
  Opposes.conflict hu.opposite B n

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
