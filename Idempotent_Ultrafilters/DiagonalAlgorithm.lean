module

public import Idempotent_Ultrafilters.DiagonalSearch
public import Idempotent_Ultrafilters.ProgramArithmeticWordStd

/-! # Two terminating searches per row of a binary cylinder array -/

@[expose] public section

namespace Idempotent_Ultrafilters

namespace Cantor.Diagonal

open Higher.Lambda.Henkin.Word

def test (u p : ℕ) := if diff u p = length u then 0 else 1

theorem test_pr : Primrec₂ test :=
  (Primrec.ite (Primrec.eq.comp diff_pr (length_pr.comp Primrec.fst))
    (Primrec.const 0) (Primrec.const 1)).to₂

theorem test_iff (u p : ℕ) : test u p = 0 ↔ ∀ i < length u, bit u i = bit p i := by
  simp [test,diff_iff]

/-- The oracle gives a word code at each paired row and column address. -/
def Covers (o : ℕ → ℕ) := ∀ i p, ∃ j, test (o (Nat.pair i j)) p = 0

variable {o : ℕ → ℕ} (d : Covers o)

namespace Covers

def hit (i p : ℕ) := Nat.find (d i p)

def half (i p : ℕ) := flip 0 (extend p (length (o (Nat.pair i (d.hit i p)))))

def round (i p : ℕ) := d.half i (d.half i p)

def stages (i : ℕ) := Nat.rec (motive := fun _ => ℕ) 0 (round d) i

def answer (i : ℕ) := bit (d.stages (i+1)) i

theorem hit_total : Total o (fun n => d.hit n.unpair.1 n.unpair.2) := by
  let u := fun (n j : ℕ) => test (o (Nat.pair n.unpair.1 j)) n.unpair.2
  have l : Total o (fun n => n.unpair.1) := Nat.RecursiveIn.left
  have r : Total o (fun n => n.unpair.2) := Nat.RecursiveIn.right
  have a := Total.binary test_pr (Total.ask.comp ((l.comp l).pair r)) (r.comp l)
  exact Total.least (u := u) a (fun i => d i.unpair.1 i.unpair.2)

theorem half_total {f g : ℕ → ℕ} (a : Total o f) (b : Total o g) :
    Total o (fun n => d.half (f n) (g n)) := by
  have c : Total o (fun n => d.hit (f n) (g n)) := by
    simpa only [Nat.unpair_pair] using d.hit_total.comp (a.pair b)
  unfold half
  exact Total.binary flip_pr (.prim (Primrec.const 0)) (Total.binary extend_pr b
    ((Total.prim length_pr).comp (Total.ask.comp (a.pair c))))

theorem stages_total : Total o d.stages := by
  have l : Total o (fun n => n.unpair.1) := Nat.RecursiveIn.left
  have r : Total o (fun n => n.unpair.2) := Nat.RecursiveIn.right
  have a := d.half_total l (d.half_total l r)
  exact Total.iterate (u := d.round) 0 a

theorem answer_total : ComputableIn {fun n => Part.some (o n)} d.answer :=
  Total.iff_computableIn.mp
    (Total.binary bit_pr (d.stages_total.comp (.prim Primrec.succ)) (.prim Primrec.id))

end Covers
end Cantor.Diagonal

end Idempotent_Ultrafilters
