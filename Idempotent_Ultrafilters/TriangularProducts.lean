module

public import Idempotent_Ultrafilters.TriangularPair
public import Idempotent_Ultrafilters.KleeneConverse
public import Idempotent_Ultrafilters.Prefix

/-! # Change of coding for ordered products and sums -/

@[expose] public section

namespace Idempotent_Ultrafilters.Triangular

open Filter

variable {u v : Ultrafilter ℕ}

def sum (r : Ultrafilter ℕ) (w : ℕ → Ultrafilter ℕ) : Ultrafilter ℕ :=
  r.bind fun i => (w i).map (pair i)

theorem mem_sum {r : Ultrafilter ℕ} {w : ℕ → Ultrafilter ℕ} (A : Set ℕ) :
    A ∈ sum r w ↔ {i | {j | pair i j ∈ A} ∈ w i} ∈ r := Iff.rfl

theorem sum_map (r : Ultrafilter ℕ) (w : ℕ → Ultrafilter ℕ) :
    sum r w = (Kleene.sum r w).map recode := by
  apply Ultrafilter.ext
  intro A
  rw [Ultrafilter.mem_map,mem_sum,Kleene.mem_sum]
  simp only [Set.mem_preimage,recode_pair]

theorem map_sum (r : Ultrafilter ℕ) (w : ℕ → Ultrafilter ℕ) :
    Kleene.sum r w = (sum r w).map recode.symm := by
  apply Ultrafilter.ext
  intro A
  rw [Ultrafilter.mem_map,mem_sum,Kleene.mem_sum]
  simp only [Set.mem_preimage,decode_pair]

def WithPrefix {I : Type} (U : Ultrafilter ℕ) (qs : List Bool) (D : Set I → Prop) : Prop :=
  ∃ F : List ℕ → (I → Bool) → ℕ → Bool, (∀ v, Continuous (F v)) ∧
    ∀ x, D (support x) ↔ QEval qs (fun t => support (F t x) ∈ U)

theorem prefix_iff (qs : List Bool) (U V W : Ultrafilter ℕ) :
    WithPrefix U qs (Product V W) ↔ WithPrefix U qs (fun A => A ∈ sum V (fun _ => W)) := by
  constructor
  · intro h
    exact reindex_same_prefix (D := Product V W) h coding
  · intro h
    have eq : Product V W = (fun A => unpair ⁻¹' A ∈ sum V (fun _ => W)) := by
      funext A
      apply propext
      simp only [mem_sum,Set.mem_preimage,unpair_pair,Product]
    rw [eq]
    exact reindex_same_prefix (D := fun A => A ∈ sum V (fun _ => W)) h unpair

/-- Reindexing does not even change the depth bound. -/
theorem tensor_iff (r : ℕ) (U V W : Ultrafilter ℕ) :
    Red U r (fun A => A ∈ sum V (fun _ => W)) ↔ Red U r (fun A => A ∈ tensor V W) := by
  change _ ↔ Red U r (fun A => A ∈ Kleene.sum V (fun _ => W))
  constructor
  · intro h
    rw [map_sum]
    exact h.precomp (Reads.preimage _)
  · intro h
    rw [sum_map]
    exact h.precomp (Reads.preimage _)

theorem avoids_iff (U : Ultrafilter ℕ) : AvoidsProducts U ↔
    ∀ V W : Ultrafilter ℕ, Free V → Free W → ∀ r,
      ¬ Red U r (fun A => A ∈ sum V (fun _ => W)) := by
  simp only [AvoidsProducts,tensor_iff]

theorem free_map (f : ℕ ≃ ℕ) (h : Free u) : Free (u.map f) := by
  intro n k
  apply h (f.symm n)
  rw [Ultrafilter.mem_map] at k
  exact mem_of_superset k fun x hx => show x = f.symm n from
    f.eq_symm_apply.mpr hx

inductive Closure (u : Ultrafilter ℕ) : Ultrafilter ℕ → Prop
  | self : Closure u u
  | image (r : Ultrafilter ℕ) (f : ℕ → ℕ) (h : Closure u r) (hf : Free (r.map f)) :
      Closure u (r.map f)
  | sum (r : Ultrafilter ℕ) (w : ℕ → Ultrafilter ℕ)
      (h : Closure u r) (hw : ∀ n, Closure u (w n)) : Closure u (sum r w)

theorem closure_iff (hu : Free u) : Closure u v ↔ Kleene.Closure u v := by
  constructor
  · intro h
    induction h with
    | self => exact .self
    | image r f _ e ih => exact .image r f ih e
    | sum r w _ _ hr hw =>
      have a := Kleene.Closure.sum r w hr hw
      rw [sum_map]
      exact .image _ _ a (free_map _ (a.free hu))
  · intro h
    induction h with
    | self => exact .self
    | image r f _ e ih => exact .image r f ih e
    | sum r w g k hr hw =>
      have a := (Kleene.Closure.sum r w g k).free hu
      rw [map_sum] at a ⊢
      exact .image _ _ (.sum r w hr hw) a

theorem reducible_iff {D : ℕ → Kleene.Code} (hd : Function.Surjective D)
    (hu : Selective.IsSelective u) (hv : Free v) : Kleene.Reducible D v u ↔ Closure u v :=
  (Kleene.reducible_iff_closure hd hu hv).trans (closure_iff hu.1).symm

end Idempotent_Ultrafilters.Triangular
