module

public import Idempotent_Ultrafilters.SecondMatrices
public import Idempotent_Ultrafilters.NumericalFrame

/-! # Graph closure by complementary existential definitions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second

open Lambda.Henkin

namespace System

variable {S : System}

theorem Base.by_witness (h : S.Base) {P : S.Num → Prop}
    {r t : S.Num → S.Num → Prop} (a : S.Matrix r) (b : S.Matrix t)
    (total : ∀ z, ∃ w, r z w) (decides : ∀ z w, r z w → (t z w ↔ P z)) :
    {z | P z} ∈ S.sets := by
  have e (z) : (∃ w, r z w ∧ t z w) ↔ P z := by
    refine ⟨fun ⟨w,d,v⟩ => (decides z w d).mp v,fun p => ?_⟩
    obtain ⟨w,d⟩ := total z
    exact ⟨w,d,(decides z w d).mpr p⟩
  have eq : {z | ∃ w, r z w ∧ t z w} = {z | P z} := Set.ext e
  rw [← eq]
  apply h.delta (a.both b) (a.both b.neg)
  intro z
  rw [e]
  refine ⟨fun p ⟨w,d,v⟩ => v ((decides z w d).mpr p),fun k => ?_⟩
  obtain ⟨w,d⟩ := total z
  exact (decides z w d).mp (Classical.byContradiction fun hn => k ⟨w,d,hn⟩)

namespace Expr

variable {x y : S.Num → S.Num → S.Num}

theorem pair (a : S.Expr x) (b : S.Expr y) : S.Expr fun i j => S.pair (x i j) (y i j) :=
  .binary Primrec₂.natPair a b

theorem left (a : S.Expr x) : S.Expr fun i j => S.left (x i j) :=
  .unary (Primrec.fst.comp Primrec.unpair) a

theorem right (a : S.Expr x) : S.Expr fun i j => S.right (x i j) :=
  .unary (Primrec.snd.comp Primrec.unpair) a

end Expr

variable (l : Tables.Base S.carrier)

include l

theorem left_pair (x y : S.Num) : S.left (S.pair x y) = x :=
  l.left x y S.zero S.zero

theorem right_pair (x y : S.Num) : S.right (S.pair x y) = y :=
  l.right x y S.zero S.zero

theorem read (f : S.FunctionGraph) {x y} (a : S.Expr x) (b : S.Expr y) :
    S.Matrix fun i j => f.val (x i j) = y i j := by
  have p : S.Matrix fun i j => f.val (S.left (S.pair (x i j) (y i j))) =
      S.right (S.pair (x i j) (y i j)) := .mem (a.pair b) f.property
  simpa only [left_pair l,right_pair l] using p

variable (h : S.Base)

include h

theorem compose (f g : S.FunctionGraph) : S.graph (fun i => f.val (g.val i)) ∈ S.sets := by
  apply h.by_witness (read l g Expr.first.left Expr.second)
    (read l f Expr.second Expr.first.right)
  · exact fun _ => ⟨_,rfl⟩
  · intro i w e
    subst w
    rfl

theorem pointwise {u : ℕ → ℕ} (p : Primrec u) (f : S.FunctionGraph) :
    S.graph (fun i => S.un p (f.val i)) ∈ S.sets := by
  apply h.by_witness (read l f Expr.first.left Expr.second)
    (.eq (.unary p .second) Expr.first.right)
  · exact fun _ => ⟨_,rfl⟩
  · intro i w e
    subst w
    rfl

theorem zip {u : ℕ → ℕ → ℕ} (p : Primrec₂ u) (f g : S.FunctionGraph) :
    S.graph (fun i => S.bin p (f.val i) (g.val i)) ∈ S.sets := by
  apply h.by_witness ((read l f Expr.first.left Expr.second.left).both
    (read l g Expr.first.left Expr.second.right))
    (.eq (.binary p Expr.second.left Expr.second.right) Expr.first.right)
  · intro z
    exact ⟨S.pair (f.val (S.left z)) (g.val (S.left z)),
      (left_pair l _ _).symm,(right_pair l _ _).symm⟩
  · rintro i w ⟨e,d⟩
    rw [← e,← d]

end System

end Idempotent_Ultrafilters.Higher.Second
