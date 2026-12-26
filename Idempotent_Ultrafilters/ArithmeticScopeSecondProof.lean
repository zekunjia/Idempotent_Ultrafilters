module

public import Idempotent_Ultrafilters.ArithmeticScopeSecond
public import Idempotent_Ultrafilters.SecondComplete
public import Idempotent_Ultrafilters.LambdaOpenAtoms
public import Idempotent_Ultrafilters.SatIterations
public import Idempotent_Ultrafilters.NumericalSatProjection

/-!
# Deriving iteration for each two-sorted arithmetic matrix

The proof packs number arguments into one register. No computation laws
for the additional function letters of a matrix are needed: pointwise
closure is sufficient for composing them inside the row operation.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second

open Lambda.Henkin Lambda.Henkin.Frame

variable {S : System} {b : S.Base} {l : Tables.Base S.carrier}

namespace Step

def Packed (b : S.Base) (l : Tables.Base S.carrier) (v : S.Num → List S.Num) : Prop :=
  ∀ j : ℕ, Poly (b.model l) [Lambda.N] fun e => (v e.2)[j]?.getD S.zero

variable {v : S.Num → List S.Num}

theorem Packed.term (d : Packed b l v) (t : Term) :
    Poly (b.model l) [Lambda.N] fun e => t.eval S (v e.2) := by
  induction t with
  | var i => exact d i
  | zero => exact .const _
  | succ _ ih => exact ih.succ
  | un h _ ih => exact ih.unary h
  | bin h _ _ ih jh => exact ih.binary h jh

theorem Packed.push (d : Packed b l v) :
    Packed b l (fun z => S.right z :: v (S.left z)) := by
  rintro (_|i)
  · exact Poly.last.right
  · exact Poly.reindex (C := b.model l) (x := fun z => (v z)[i]?.getD S.zero) (y := S.left) (d i)
      Poly.last.left

theorem one (b : S.Base) (l : Tables.Base S.carrier) : Packed b l fun z => [z] := by
  rintro (_|i)
  · exact Poly.last
  · exact Poly.const (C := b.model l) S.zero

theorem operation {n : ℕ} {p : Form} (a : Step n p)
    {B : Set S.Num} (m : B ∈ S.sets) (d : Packed b l v) :
    ∃ u : Op (b.model l), ∀ (Y : Set S.Num) (z : S.Num),
      u.eval (fun i : S.Num => i ∈ Y) z ↔ p.holds S (v z) [Y,B] := by
  induction a generalizing v with
  | @eq _ t w _ _ =>
    exact ⟨.test (fun z => t.eval S (v z) = w.eval S (v z))
      (Numeric.eq (d.term t) (d.term w)),fun _ _ => Iff.rfl⟩
  | @prev _ t _ =>
    exact ⟨.pre (fun z => t.eval S (v z)) (d.term t) .read,fun _ _ => Iff.rfl⟩
  | @base _ t _ =>
    let x : S.FunctionGraph := ⟨System.bit B,System.graph_bit b m⟩
    exact ⟨.test (fun z => x.val (t.eval S (v z)) = S.zero)
      (Numeric.zero (Poly.read (C := b.model l) x (d.term t))),fun _ _ => System.bit_zero b _⟩
  | neg _ ih =>
    obtain ⟨u,h⟩ := ih d
    exact ⟨.neg u,fun Y z => not_congr (h Y z)⟩
  | both _ _ ih jh =>
    obtain ⟨u,h⟩ := ih d
    obtain ⟨w,k⟩ := jh d
    exact ⟨.conj u w,fun Y z => and_congr (h Y z) (k Y z)⟩
  | ex _ ih =>
    obtain ⟨u,h⟩ := ih d.push
    refine ⟨.ex u,fun Y z => exists_congr fun j => ?_⟩
    have a := h Y (S.pair z j)
    rw [System.left_pair l z j,System.right_pair l z j] at a
    exact a

end Step

theorem iteration_of_truth (b : S.Base) (l : Tables.Base S.carrier)
    (a : Tables.Syntax S.carrier) (t : S.Truth) {p : Form} (d : Step 1 p) :
    (iterate p).holds S [] [] := by
  let C := b.model l
  let : C.SyntaxLaws := ⟨fun _ => a⟩
  have h : C.SatAll := (System.truth_iff b l).mp t
  have hu : C.Projects := ⟨C.project_of_sat h⟩
  rw [holds_iterate S d]
  intro B m
  let x : S.FunctionGraph := ⟨System.bit B,System.graph_bit b m⟩
  obtain ⟨u,e⟩ := d.operation m (Step.one b l)
  obtain ⟨y,f,g⟩ := u.table hu h.iterations (A := fun i => x.val i = S.zero)
    (Numeric.zero (Poly.read (C := b.model l) x Poly.last))
  refine ⟨System.zeroSet y,System.zeros b l y,fun z => (f z).trans (System.bit_zero b z),?_⟩
  intro i z
  exact (g i z).trans (e {j | S.pair i j ∈ System.zeroSet y} z)

theorem iteration {p : Form} (d : Step 1 p) : Ground.Proof tests (truth.imp (iterate p)) := by
  apply Ground.complete
  intro S b k
  rw [Form.holds_imp,holds_truth]
  have a := (tests_iff S).mp k
  simp only [System.tests,List.forall_mem_append] at a
  exact fun t => iteration_of_truth b ((Tables.valid_tests _).mp a.1.1.1.1)
    ((Tables.valid_syntaxTests _).mp a.1.1.1.2) t d

end Idempotent_Ultrafilters.Higher.Second
