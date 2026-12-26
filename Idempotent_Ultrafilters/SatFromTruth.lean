module

public import Idempotent_Ultrafilters.LambdaUniformRank
public import Idempotent_Ultrafilters.SatFromTruthBase
public import Idempotent_Ultrafilters.SatAdvanceStep

/-!
# Satisfaction from uniform ranked truth

The simultaneous update at a formula code p uses only cells of smaller
formulas. The iteration is internal, so the diagonal works for every
code in the chain, not only the standard ones.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {C : Frame indexed} {A : C.Num → Prop}

theorem satisfaction_of_rows [C.DomainLaws] (hu : C.Projects) {Y : C.Num → C.Num → Prop}
    (y : Binary C Y) (rows : C.update.Rows (fun z => A (C.right z)) Y) : C.HasSat A := by
  have base := rows_oracle (A := A) rows y
  have stable : ∀ r p s, C.LT p r → (Y r (C.cell p s) ↔ Y (C.succ p) (C.cell p s)) := by
    apply y.stabilize_cells hu
    intro r ih p s lt
    rw [rows.2 r, rows.2 (C.succ r)]
    exact update_step (fun n => (base r n).trans (base (C.succ r) n).symm) ih p s lt
  obtain ⟨t,b,diagonal⟩ := y.diagonal_bits
  have read (p s) : C.satAt t p s ↔ C.update.eval (Y p) (C.cell p s) :=
    (diagonal p s).trans (rows.2 p _)
  have earlier {p r} (lt : C.LT p r) (s) : Y r (C.cell p s) ↔ C.satAt t p s :=
    (stable r p s lt).trans (diagonal p s).symm
  refine ⟨t,b,?_⟩
  constructor
  · exact fun i j s => (read _ _).trans (C.update_0 _ i j s)
  · exact fun i j s => (read _ _).trans (C.update_1 _ i j s)
  · intro k x s h
    rw [read,C.update_pred _ k x s h,base]
  · intro p s
    rw [read _ s,C.update_3,earlier (C.neg_lt p)]
  · intro p q s
    obtain ⟨l,r⟩ := C.both_lt p q
    rw [read _ s,C.update_4,earlier l,earlier r]
  · intro i p s
    rw [read _ s,C.update_5]
    exact exists_congr fun m => earlier (C.quant_lt i p) _

theorem Iterations.satisfaction [C.DomainLaws] (ht : C.Iterations) (hu : C.Projects)
    (a : Numeric C [N] fun e => A e.2) : C.HasSat A := by
  obtain ⟨Y,y,rows⟩ := C.update.iterate hu ht (A := fun z => A (C.right z))
    (a.sub_one (P := A) Poly.last.right)
  exact satisfaction_of_rows hu y rows

variable {C : Frame} {A : C.Num → Prop}

theorem Truth.satisfaction (ht : C.Truth) (hu : C.Projects)
    (a : Numeric C [N] fun e => A e.2) : C.HasSat A :=
  ht.iterations.satisfaction hu a

theorem Truth.satAll (ht : C.Truth) (hu : C.Projects) : C.SatAll :=
  fun b => ht.satisfaction hu (Numeric.zero (Poly.read b Poly.last))

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
