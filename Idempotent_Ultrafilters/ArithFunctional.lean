module

public import Idempotent_Ultrafilters.ArithSpace
public import Idempotent_Ultrafilters.ArithDomain
public import Idempotent_Ultrafilters.ArithUltrafilter

/-!
# Free functionals in the arithmetic type structure

The good families of type-one maps are exactly the jointly arithmetic
arrays. Row abstraction follows for every type-two map. Applying the
row-preserving ultrafilter to zero sets gives a map of this type, not
merely an external functional on the arithmetic reals.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Arith

open Filter Set
open scoped Classical

def realEquiv : Map num num ≃ arithmetic.Real where
  toFun x := ⟨x.act,x.preserves (x := id) (Fn.prim Primrec.id)⟩
  invFun x := ⟨x.val,fun hx => Fn.comp x.property hx⟩
  left_inv _ := rfl
  right_inv _ := rfl

def asFunctional (F : Map (arrow num num) num) : arithmetic.Functional :=
  fun x => F (realEquiv.symm x)

theorem good_rows_iff {F : ℕ → (arrow num num)} :
    (arrow num num).good F ↔ Fn (fun p : ℕ × ℕ => F p.1 p.2) := by
  constructor
  · intro h
    have h' : Fn (fun n : ℕ => F n.unpair.1 n.unpair.2) :=
      h (Fn.prim (Primrec.fst.comp Primrec.unpair)) (Fn.prim (Primrec.snd.comp Primrec.unpair))
    have p : Primrec (fun i : ℕ × ℕ => Nat.pair i.1 i.2) := Primrec.encode
    simpa only [Nat.unpair_pair] using h'.pre p
  · intro h σ hσ x hx
    exact h.comp (hσ.pair hx)

theorem abstraction : Internal.Abstraction arithmetic (Set.range asFunctional) := by
  rintro _ ⟨F,rfl⟩ a rows e
  apply F.preserves (x := fun n => realEquiv.symm (rows n))
  apply good_rows_iff.mpr
  have he : (fun p : ℕ × ℕ => (rows p.1).val p.2) =
      fun p => a.val (Nat.pair p.1 p.2) := funext fun _ => e _ _
  change Fn (fun p : ℕ × ℕ => (rows p.1).val p.2)
  rw [he]
  exact Fn.pre a.property Primrec.encode

theorem functional_iff {μ : arithmetic.Functional} :
    μ ∈ Set.range asFunctional ↔ Internal.Abstraction arithmetic {μ} := by
  constructor
  · intro hm F e
    obtain rfl := Set.mem_singleton_iff.mp e
    exact abstraction F hm
  · intro h
    let f : (arrow num num) → num := fun x => μ (realEquiv x)
    have preserves {F : ℕ → (arrow num num)} (hf : (arrow num num).good F) :
        num.good (f ∘ F) := by
      let a : arithmetic.Real :=
        ⟨fun n => F n.unpair.1 n.unpair.2,(good_rows_iff.mp hf).pre Primrec.unpair⟩
      apply h μ rfl a (fun n => realEquiv (F n))
      intro n m
      change F n m = F (Nat.unpair (Nat.pair n m)).1 (Nat.unpair (Nat.pair n m)).2
      rw [Nat.unpair_pair]
    exact ⟨⟨f,preserves⟩,rfl⟩

theorem free_functional : ∃ U : Map (arrow num num) num, arithmetic.FreeUF (asFunctional U) := by
  obtain ⟨E,he,rows⟩ := row_ultrafilter
  let Z (x : arithmetic.Real) := {n | x.val n = 0}
  let test : (arrow num num) → num := fun x => if Z (realEquiv x) ∈ E then 0 else 1
  have preserves {F : ℕ → (arrow num num)} (hf : (arrow num num).good F) :
      num.good (test ∘ F) := by
    have ha : A fun p : ℕ × ℕ => F p.1 p.2 = 0 :=
      A.equal (good_rows_iff.mp hf) (Fn.prim (Primrec.const 0))
    exact Fn.test (rows _ ha)
  let U : Map (arrow num num) num := ⟨test,preserves⟩
  have eq (x : arithmetic.Real) : asFunctional U x = 0 ↔ Z x ∈ E := by
    change (if Z x ∈ E then (0 : ℕ) else 1) = 0 ↔ _
    simp
  have cap (x y : arithmetic.Real) : Z (arithmetic.cap x y) = Z x ∩ Z y := by
    ext n
    change max (x.val n) (y.val n) = 0 ↔ x.val n = 0 ∧ y.val n = 0
    omega
  refine ⟨U,?_⟩
  constructor
  · intro x
    have bar : Z (arithmetic.bar x) = (Z x)ᶜ := by
      ext n
      change 1 - x.val n = 0 ↔ ¬ x.val n = 0
      omega
    rw [eq,eq,bar,Ultrafilter.compl_mem_iff_notMem]
    exact Classical.em _
  · intro x y
    rw [eq,eq,cap]
    exact fun h => mem_of_superset h inter_subset_right
  · intro x y
    rw [eq,eq,eq,cap]
    exact fun hx hy => inter_mem hx hy
  · intro x hx n
    exact Filter.nonempty_of_mem (inter_mem (he.tail (n+1)) ((eq x).mp hx))
  · intro x
    have sign : Z (arithmetic.sign x) = Z x := by
      ext n
      change min (x.val n) 1 = 0 ↔ x.val n = 0
      omega
    change (if Z x ∈ E then (0 : ℕ) else 1) = if Z (arithmetic.sign x) ∈ E then 0 else 1
    rw [sign]

end Idempotent_Ultrafilters.Higher.Arith
