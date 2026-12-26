module

public import Idempotent_Ultrafilters.LambdaUniformRank
public import Idempotent_Ultrafilters.SatAdvance
public import Idempotent_Ultrafilters.SatFromTruth
public import Idempotent_Ultrafilters.NumericalMixed

/-! # Uniform approximation for compositional truth with interleaved inputs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

open Internal

variable {C : Frame indexed} {A : C.Num → Prop} {T : C.Real}

variable {B : C.Real}

/-- The query normalizes the assignment. On codes with the required domain
this normalization is the identity. -/
def asserts (B : C.Real) (i : C.Num) (X : C.Real) : Prop :=
  ∃ T, C.Bits T ∧ C.Clauses (C.mixed B X) T ∧ C.satAt T (C.left i) (C.right i)

def startOracle (B : C.Real) (z : C.Num) (X : C.Real) :=
  C.mixed B X (C.right z)

def inspection (C : Frame indexed) (i : C.Num) :=
  C.pair (C.succ (C.left i)) (C.cell (C.left i) (C.right i))

theorem asserts_iff [C.DomainLaws] (ht : C.Iterations) (hu : C.Projects) (i : C.Num) (X : C.Real) :
    C.update.accepts (startOracle B) (C.inspection i) X ↔ asserts B i X := by
  simp only [Op.accepts,inspection,left_pair,right_pair]
  have eq (t) (r : C.update.Rows (fun z => startOracle B z X) (C.column t))
      (T) (h : C.Clauses (C.mixed B X) T) :=
    update_agrees (A := C.mixed B X) hu r (Y := C.column t)
      (Numeric.column t Poly.last.wk Poly.last) h _ (C.left i) (C.right i) (C.lt_succ _)
  have d := C.mixed_numeric B X
  constructor
  · rintro ⟨t,r,y⟩
    obtain ⟨T,b,h⟩ := ht.satisfaction hu (A := C.mixed B X) d
    exact ⟨T,b,h,(eq t r T h).mp y⟩
  · rintro ⟨T,b,h,y⟩
    obtain ⟨t,r⟩ := C.update.table hu ht (A := fun z => startOracle B z X)
      (d.sub_one (P := C.mixed B X) Poly.last.right)
    exact ⟨t,r,(eq t r T h).mpr y⟩

theorem asserts_approx [C.DomainLaws] (ht : C.Iterations) (hu : C.Projects) (B : C.Real) :
    C.Approx (asserts B) := by
  have a : C.Approx (startOracle B) :=
    (C.mixed_approx B).reindex (f := C.right) Poly.last.right
  have d (X) : Numeric C [N] fun e => startOracle B e.2 X :=
    (C.mixed_numeric B X).sub_one (P := C.mixed B X) Poly.last.right
  apply ((C.update.approx hu ht d a).reindex (f := C.inspection)
    (Poly.last.left.succ.pair (Poly.last.left.cell Poly.last.right))).congr
  exact fun i X _ => asserts_iff ht hu i X

def Valid (C : Frame indexed) (i : C.Num) : Prop :=
  C.trim (C.left i) (C.right i) = C.right i

theorem asserts_valid (B X : C.Real) {n : C.Num} (d : C.Valid n) :
    asserts B n X ↔
      ∃ T, (C.Bits T ∧ C.Clauses (C.mixed B X) T) ∧ C.read T n = C.zero := by
  unfold Valid at d
  simp only [asserts, satAt, d, column, pair_left_right, and_assoc]

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
