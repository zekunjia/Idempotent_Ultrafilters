module

public import Idempotent_Ultrafilters.MassObserveReadout

/-! # A closed well-founded catalog realizing all translated observations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

open Words Law Law.Orbit

set_option synthInstance.maxSize 512
variable (d : System N W v R)

namespace ListAll

variable {d} (l : d.ListAll) (c : Word ≃ ℕ)

private noncomputable def assemble (t : ℕ → Sample × ℕ → Bool) (h : ∀ i, Measurable (t i))
    (i : ℕ) (prev : ∀ j, l.child j i → Law.Term) : Law.Term :=
  .node (t i) (h i) (fun n => match n with
    | 0 => none
    | j+1 => if a : l.child j i then some (prev j a) else none)

private noncomputable def trees (t : ℕ → Sample × ℕ → Bool) (h : ∀ i, Measurable (t i)) :=
  l.founded.fix (C := fun _ => Law.Term) (l.assemble t h)

private theorem tree_test (t : ℕ → Sample × ℕ → Bool) (h : ∀ i, Measurable (t i)) (i : ℕ) :
    (l.trees t h i).test = t i := by
  rw [trees,WellFounded.fix_eq]
  rfl

private theorem tree_child (t : ℕ → Sample × ℕ → Bool) (h : ∀ i, Measurable (t i))
    (i n : ℕ) : (l.trees t h i).child n = (l.slot i n).map (l.trees t h) := by
  rw [trees,WellFounded.fix_eq,assemble,Law.Term.child]
  cases n with
  | zero => rfl
  | succ j => by_cases e : l.child j i <;> simp [slot,e]

theorem catalog (hv : Set.univ ∈ v) :
    ∃ C : Catalog, Interprets d.law c.toEmbedding l.pos (Listing.ofCatalog C).tests := by
  obtain ⟨t,h,inj,ae⟩ := l.reads_test c hv
  have it : Function.Injective (l.trees t h) := by
    intro i j eq
    apply inj
    rw [← l.tree_test t h i,eq,l.tree_test]
  let C : Catalog := ⟨l.trees t h,it,l.slot,l.tree_child t h⟩
  refine ⟨C,?_⟩
  filter_upwards [ae] with y hy
  intro i m
  change (l.trees t h i).test (l.feed c i y,m) = _
  rw [l.tree_test,hy]

end ListAll

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
