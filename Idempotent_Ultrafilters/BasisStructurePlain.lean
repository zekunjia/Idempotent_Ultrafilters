module

public import Idempotent_Ultrafilters.BasisStructureTests

/-! # Compiling the countable-structure test to the two-sorted language -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.BasisStructure

open Mixed Mixed.PlainRelationOn

variable {n r k : ℕ} {S : Family}

private theorem equal_on (i j : Fin n) :
    PlainRelationOn S fun v : Tuple n r => v.1 i = v.1 j :=
  ⟨.atom (.eq (.var i) (.var j)),trivial,fun _ _ => Iff.rfl⟩

theorem edge_on (d : Fin r) (i j : Fin n) :
    PlainRelationOn S fun v : Tuple n r => edge (v.2 d) (v.1 i) (v.1 j) :=
  mem ((((Numeric.var i).add (Numeric.var j)).mul
    ((Numeric.var i).add (Numeric.var j))).add (Numeric.var i)) d

theorem sat_on (φ : ForcingName.Formula k) (d : Fin r) (e : Fin k → Fin n) :
    PlainRelationOn S fun v : Tuple n r => sat (v.2 d) φ (v.1 ∘ e) := by
  induction φ generalizing n with
  | eq i j => exact equal_on (e i) (e j)
  | mem i j => exact edge_on d (e i) (e j)
  | neg _ ih => exact (ih e).neg
  | and _ _ ih jh => exact (ih e).conj (jh e)
  | ex a ih =>
    simp only [sat]
    apply PlainRelationOn.exNat
    apply (ih (Mixed.shift e)).congr
    intro v _
    have he : v.1 ∘ Mixed.shift e = Fin.cons (v.1 0) ((restNat v).1 ∘ e) := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [he]
    rfl

theorem founded_on (d : Fin r) :
    PlainRelationOn S fun v : Tuple n r => Founded S (v.2 d) := by
  unfold Founded
  apply allSet
  apply imp
  · apply PlainRelationOn.exNat
    exact mem (Numeric.var 0) 0
  apply PlainRelationOn.exNat
  apply conj (mem (Numeric.var 0) 0)
  apply PlainRelationOn.allNat
  exact (mem (Numeric.var 0) 0).imp (edge_on d.succ 0 1).neg

theorem extensional_on (d : Fin r) :
    PlainRelationOn S fun v : Tuple n r => Extensional (v.2 d) := by
  unfold Extensional
  apply PlainRelationOn.allNat
  apply PlainRelationOn.allNat
  apply imp
  · apply PlainRelationOn.allNat
    exact (edge_on d 0 2).iff (edge_on d 0 1)
  exact equal_on 1 0

theorem total_on (d : Fin r) :
    PlainRelationOn S fun v : Tuple n r => Total (v.2 d) := by
  unfold Total
  apply PlainRelationOn.allNat
  apply PlainRelationOn.exNat
  apply conj (edge_on d 1 0)
  apply PlainRelationOn.allNat
  exact (edge_on d 2 0).imp (equal_on 1 0)

theorem positions_on (a d : Fin r) :
    PlainRelationOn S fun v : Tuple n r => Positions (v.2 a) (v.2 d) := by
  unfold Positions
  apply PlainRelationOn.allNat
  apply PlainRelationOn.allNat
  apply imp (edge_on d 1 0)
  apply PlainRelationOn.allNat
  apply PlainRelationOn.iff (edge_on a 0 1)
  apply PlainRelationOn.exNat
  exact (lt (Numeric.var 0) (Numeric.var 3)).conj (edge_on d 0 1)

theorem mark_on (a d : Fin r) (x : Fin n) (X : Fin r) :
    PlainRelationOn S fun v : Tuple n r => Mark (v.2 a) (v.2 d) (v.1 x) (v.2 X) := by
  unfold Mark
  apply PlainRelationOn.allNat
  apply PlainRelationOn.iff (edge_on a 0 x.succ)
  apply PlainRelationOn.exNat
  exact (mem (Numeric.var 0) X).conj (edge_on d 0 1)

theorem test_on (φ : ForcingName.Formula 2) (X Y : Fin r) :
    PlainRelationOn S fun v : Tuple n r => Test S φ (v.2 X) (v.2 Y) := by
  unfold Test
  apply exSet
  apply conj (founded_on 0)
  apply conj (extensional_on 0)
  apply exSet
  apply conj (total_on 0)
  apply conj (positions_on 1 0)
  apply PlainRelationOn.exNat
  apply PlainRelationOn.exNat
  apply conj (mark_on 1 0 1 X.succ.succ)
  apply conj (mark_on 1 0 0 Y.succ.succ)
  let slots : Fin 2 → Fin (n+2) := Fin.cons 1 (Fin.cons 0 Fin.elim0)
  apply (sat_on φ 1 slots).congr
  intro v _
  have he : v.1 ∘ slots = Fin.cons (v.1 1) (Fin.cons (v.1 0) Fin.elim0) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact Fin.elim0 j
  rw [he]
  rfl

theorem plain {M : Set V} (h : ForcingName.TransitiveZF M) (φ : ForcingName.Formula 2) :
    PlainOrderOn (reals M) (Represents M φ) := by
  obtain ⟨ψ,p,e⟩ := test_on (n := 0) (r := 2) (S := reals M) φ 0 1
  exact ⟨ψ,p,fun X mx Y my => (represents_iff h φ).trans
    (e (Fin.elim0,push X (push Y Fin.elim0)) (push_mem mx (push_mem my (fun i => Fin.elim0 i))))⟩

end Idempotent_Ultrafilters.Universe.BasisStructure
