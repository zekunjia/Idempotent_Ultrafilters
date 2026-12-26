module

public import Idempotent_Ultrafilters.LambdaUniformRank
public import Idempotent_Ultrafilters.LambdaEnrichedDepth
public import Idempotent_Ultrafilters.LambdaTables
public import Idempotent_Ultrafilters.NumericalBits

/-!
# Single-set evaluations at arbitrary internal tree heights

Only addresses of depth at most the requested height are constrained.
The evaluating set has one bit per address, with no rank coordinate.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.VarTree

variable {indexed : Bool}

open Frame

variable {C : Frame indexed} {h r z : C.Num} {c X V t : C.Real}

def AtHeight (h : C.Num) (c X V : C.Real) :=
  C.Bits V ∧
    (∀ z, level C z = h → (C.read V z = C.zero ↔ leaves c z X)) ∧
    ∀ z, C.LT (level C z) h →
      (C.read V z = C.zero ↔ (op c).eval (fun w => C.read V w = C.zero) z)

private def Slice (h r z : C.Num) := C.binary Primrec.nat_add (level C z) r = h

variable [Laws C]

private theorem slice_zero : Slice (C := C) h C.zero z ↔ level C z = h := by
  cases indexed with
  | false => unfold Slice; rw [show C.binary Primrec.nat_add (level C z) C.zero = level C z from
      (treeRules C).addZero (level C z) C.zero C.zero C.zero]
  | true =>
    have v := Computes.var C (fun _ => level C z) 0
    have d : C.binary Primrec.nat_add (level C z) C.zero = level C z :=
      ((v.binary (Computes.zero C _) Primrec.nat_add).eq v).valid fun _ => rfl
    rw [Slice, d]

private theorem slice_root (h : C.Num) : Slice (C := C) h h C.zero := by
  cases indexed with
  | false => rw [Slice,level_root]; exact (treeRules C).zeroAdd h C.zero C.zero C.zero
  | true =>
    rw [Slice, level_root]
    have v := Computes.var C (fun _ => h) 0
    exact (((Computes.zero C _).binary v Primrec.nat_add).eq v).valid fun _ => Nat.zero_add _

private theorem Slice.remaining (d : Slice (C := C) h r z) :
    C.binary Primrec.nat_sub h (level C z) = r := by
  cases indexed with
  | false => exact (treeRules C).remaining (level C z) r h C.zero d
  | true =>
    have a := Computes.var C (args3 (level C z) r h)
    exact ((((a 0).binary (a 1) Primrec.nat_add).eq (a 2)).imp
      (((a 2).binary (a 0) Primrec.nat_sub).eq (a 1))).valid (fun _ => by omega) d

private theorem Slice.below (d : Slice (C := C) h (C.succ r) z) :
    C.LT (level C z) h := by
  cases indexed with
  | false => exact (treeRules C).below (level C z) r h C.zero d
  | true =>
    have a := Computes.var C (args3 (level C z) r h)
    exact ((((a 0).binary (a 1).succ Primrec.nat_add).eq (a 2)).imp
      ((a 0).lt (a 2))).valid (fun _ => by omega) d

private theorem Slice.child (d : Slice (C := C) h (C.succ r) z) (i : C.Num) :
    Slice (C := C) h r (C.binary FixedTree.child_pr z i) := by
  cases indexed with
  | false => rw [Slice,level_child]; exact (treeRules C).shift (level C z) r h C.zero d
  | true =>
    rw [Slice,level_child]
    have a := Computes.var C (args3 (level C z) r h)
    exact ((((a 0).binary (a 1).succ Primrec.nat_add).eq (a 2)).imp
      (((a 0).succ.binary (a 1) Primrec.nat_add).eq (a 2))).valid (fun _ => by omega) d

private theorem slice_of_below (d : C.LT (level C z) h) :
    ∃ r, Slice (C := C) h (C.succ r) z := by
  cases indexed with
  | false => exact ⟨_,(treeRules C).lower (level C z) h C.zero C.zero d⟩
  | true =>
    have a := Computes.var C (args2 (level C z) h)
    have b := (a 1).binary (a 0).succ Primrec.nat_sub
    exact ⟨_, (((a 0).lt (a 1)).imp
      (((a 0).binary b.succ Primrec.nat_add).eq (a 1))).valid (fun _ => by omega) d⟩

omit [Laws C] in
private theorem child_congr {P Q : C.Num → Prop}
    (e : ∀ i, P (C.binary FixedTree.child_pr z i) ↔ Q (C.binary FixedTree.child_pr z i)) :
    (op c).eval P z ↔ (op c).eval Q z := by
  rw [eval_op,eval_op]
  exact or_congr (and_congr Iff.rfl (exists_congr e))
    (and_congr Iff.rfl (forall_congr' e))

private theorem extract (h : C.Num)
    (rows : (op c).Rows (fun z => leaves c z X) (C.column t)) :
    ∃ V, AtHeight h c X V ∧ (C.read V C.zero = C.zero ↔ C.column t h C.zero) := by
  let P (z : C.Num) := C.column t (C.binary Primrec.nat_sub h (level C z)) z
  have test : Numeric C [N] (fun e => P e.2) :=
    Numeric.column t ((Poly.const h).binary Primrec.nat_sub (Poly.last.unary depth_pr)) Poly.last
  obtain ⟨V,bits,ev⟩ := Numeric.bits (P := P) test
  have agree {r z : C.Num} (s : Slice (C := C) h r z) :
      C.read V z = C.zero ↔ C.column t r z := by
    rw [ev]; unfold P; rw [← s.remaining]
  refine ⟨V, ⟨bits,fun z e => (agree (slice_zero.mpr e)).trans (rows.1 z),?_⟩,
    agree (slice_root h)⟩
  intro z e
  obtain ⟨r,hr⟩ := slice_of_below e
  exact (agree hr).trans ((rows.2 r z).trans (child_congr fun i => (agree (hr.child i)).symm))

private theorem AtHeight.agree (a : AtHeight h c X V) (hu : C.Projects)
    (rows : (op c).Rows (fun z => leaves c z X) (C.column t)) :
    ∀ r z, Slice (C := C) h r z → (C.read V z = C.zero ↔ C.column t r z) := by
  let P (r : C.Num) := ∀ z, Slice (C := C) h r z →
    (C.read V z = C.zero ↔ C.column t r z)
  have test : Numeric C [N] (fun e => P e.2) := by
    unfold P
    apply Numeric.all hu
    have d : Poly C [N,N] (fun e => level C e.2) := Poly.last.unary depth_pr
    exact (Numeric.eq (d.binary Primrec.nat_add Poly.last.wk) (.const h)).imp
      ((Numeric.zero (Poly.read V Poly.last)).iff (Numeric.column t Poly.last.wk Poly.last))
  apply Numeric.induct (P := P) test
  · intro z s
    exact (a.2.1 z (slice_zero.mp s)).trans (rows.1 z).symm
  · intro r ih z s
    exact (a.2.2 z s.below).trans ((child_congr fun i => ih _ (s.child i)).trans (rows.2 r z).symm)

theorem root_iff (hu : C.Projects) (ht : C.Iterations) (h : C.Num) (c X : C.Real) :
    (∃ V, AtHeight h c X V ∧ C.read V C.zero = C.zero) ↔ root c h X := by
  constructor
  · rintro ⟨V,a,e⟩
    obtain ⟨t,rows⟩ := (op c).table hu ht (A := fun z => leaves c z X) (leaves_numeric hu _ _)
    exact ⟨t,rows,(a.agree hu rows h C.zero (slice_root h)).mp e⟩
  · rintro ⟨t,rows,e⟩
    obtain ⟨V,a,g⟩ := extract h rows
    exact ⟨V,a,g.mpr e⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.VarTree
