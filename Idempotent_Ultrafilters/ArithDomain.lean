module

public import Idempotent_Ultrafilters.ArithMaps

/-!
# A standard-number domain consisting of the arithmetic functions

On each primitive-recursively coded sort, the represented predicates
are exactly the arithmetic predicates. This gives uniform comprehension
including projection, not just separate representations of sections.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Arith

open Encodable
open scoped Classical

theorem scan_arithmetic {f : ℕ → ℕ} (hf : Fn f) : Fn (detect f) := by
  let P (n : ℕ) := ∃ i < n, f i = 0
  have hp : A P := by
    unfold P
    apply A.ex
    exact (A.prim (Primrec.nat_lt.comp Primrec.snd Primrec.fst)).conj
      (A.equal (hf.comp (Fn.prim Primrec.snd)) (Fn.prim (Primrec.const 0)))
  have bound (n : ℕ) : detect f n ≤ 1 := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (min_le_right (f n) (detect f n)).trans ih
  have eq : detect f = fun n => if P n then 0 else 1 := by
    funext n
    have e : detect f n = 0 ↔ P n := detect_zero f n
    have le := bound n
    split
    · exact e.mpr ‹P n›
    · have ne := mt e.mp ‹¬ P n›
      omega
  rw [eq]
  exact Fn.test hp

def arithmetic : Domain where
  carrier := {f | Fn f}
  const_mem := fun n => Fn.prim (Primrec.const n)
  bar_mem := by
    intro f hf
    exact (Fn.prim (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id)).comp hf
  cap_mem := by
    intro f hf g hg
    exact (Fn.prim (Primrec.nat_max.comp Primrec.fst Primrec.snd)).comp (Fn.pair hf hg)
  sign_mem := by
    intro f hf
    exact (Fn.prim (Primrec.nat_min.comp Primrec.id (Primrec.const 1))).comp hf
  detect_mem := fun _ hf => scan_arithmetic hf

theorem numerical : Internal.Numerical arithmetic where
  prim := fun _ hf => Fn.prim hf
  comp := fun x y => Fn.comp x.property y.property
  pair := fun x y => (Fn.prim Primrec.encode).comp (Fn.pair x.property y.property)

theorem coded_iff {α : Type} [Primcodable α] {p : α → Prop} :
    Coded arithmetic p ↔ A p := by
  constructor
  · rintro ⟨f,hf⟩
    have h : Fn f.val := f.property
    exact (A.equal (h.comp (Fn.prim Primrec.encode)) (Fn.prim (Primrec.const 0))).congr
      fun a => (hf a).symm
  · rintro ⟨φ,hφ⟩
    let P := φ.eval (fun _ => False)
    have hp : A P := ⟨φ,fun _ => Iff.rfl⟩
    let f : ℕ → ℕ := fun n => if P n then 0 else 1
    have hf : Fn f := Fn.test hp
    refine ⟨⟨f,hf⟩,fun a => ?_⟩
    change f (encode a) = 0 ↔ p a
    simp [f,P,hφ]

theorem comprehension : Comprehension arithmetic where
  atom h := coded_iff.mpr (A.prim h)
  map h g := coded_iff.mpr ((coded_iff.mp h).pre g)
  project := by
    intro α β _ _ p h
    exact coded_iff.mpr (A.ex (P := fun a b => p (a,b)) (coded_iff.mp h))

end Idempotent_Ultrafilters.Higher.Arith
