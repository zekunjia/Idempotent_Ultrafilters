module

public import Idempotent_Ultrafilters.MixedDomainSlots
public import Idempotent_Ultrafilters.BasisStructureEncode
public import Idempotent_Ultrafilters.UniverseEncoding

/-! # Joining a countable collection of sets to a real sort -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.MixedDomain

open Mixed Set

variable {n r k : ℕ} {S W : Family}

/-- The range need not be transitive at the predicate for the family.
Every other indexed object has all its elements indexed. -/
structure Index (S W : Family) (e : ℕ → V) : Prop where
  injective : Function.Injective e
  predicate : family W ∈ range e
  distinct : ∀ X, family W ≠ real X
  closed : ∀ i, e i ≠ family W → ∀ z ∈ e i, z ∈ range e
  numbers : ∀ i, nat i ∈ range e
  edges : ∃ r ∈ S, ∀ i j, BasisStructure.edge r i j ↔ e i ∈ e j
  positions : ∃ d ∈ S, ∀ n i, BasisStructure.edge d n i ↔ nat n = e i

variable {e : ℕ → V}

theorem Index.exists_of_small {M : Set V} {C : V} (h : ForcingName.TransitiveZF M)
    (m : C ∈ M) (s : SmallSet M C) (p : family W ∈ C) (d : ∀ X, family W ≠ real X)
    (c : ∀ x ∈ C, x ≠ family W → ∀ z ∈ x, z ∈ C) (a : ∀ i, nat i ∈ C) :
    ∃ e, range e = {z | z ∈ C} ∧ Index (reals M) W e := by
  have inf : {z | z ∈ C}.Infinite := by
    apply (infinite_range_of_injective nat_inj).mono
    rintro _ ⟨i,rfl⟩
    exact a i
  obtain ⟨e,me,inj,er⟩ := BasisStructure.enumerate_small h m s inf
  have hn (i) : nat i ∈ range e := by rw [er]; exact a i
  refine ⟨e,er,inj,by rw [er]; exact p,d,?_,hn,BasisStructure.edges h me,?_⟩
  · intro i ne z hz
    have t : e i ∈ C := (Set.ext_iff.mp er _).mp (mem_range_self i)
    exact (Set.ext_iff.mp er z).mpr (c _ t ne z hz)
  · obtain ⟨f,mf,nf⟩ := BasisStructure.locations h me hn
    exact ⟨_,numeric_real h mf,fun n i => by rw [BasisStructure.edge,cell_mem,← nf n,inj.eq_iff]⟩

inductive Value (S : Family) (e : ℕ → V) : (Tuple n r → V) → Prop
  | indexed {i} (h : Numeric i) : Value S e fun v => e (i v)
  | subset {X} (h : Slot S X) : Value S e fun v => real (X v)

variable {x y : Tuple n r → V}

theorem Value.number (h : Value S e x) : Value S e fun v : Tuple (n+1) r => x (restNat v) := by
  cases h with
  | indexed i => exact .indexed (upNum i)
  | subset p => exact .subset p.number

theorem Value.set (h : Value S e x) : Value S e fun v : Tuple n (r+1) => x (restSet v) := by
  cases h with
  | indexed i => exact .indexed (upSet i)
  | subset p => exact .subset p.set

theorem Index.mark (a : Index S W e) {i j : Tuple n r → ℕ}
    (hi : Numeric i) (hj : Numeric j) : Rel S W fun v => nat (i v) = e (j v) := by
  obtain ⟨_,m,t⟩ := a.positions
  exact (edge m hi hj).congr fun _ _ => t _ _

theorem Index.member (a : Index S W e) {i : Tuple n r → ℕ}
    (hi : Numeric i) (hy : Value S e y) : Rel S W fun v => e (i v) ∈ y v := by
  cases hy with
  | indexed hj =>
    obtain ⟨_,m,t⟩ := a.edges
    exact (edge m hi hj).congr fun _ _ => t _ _
  | @subset X h =>
    apply (Rel.exNum (fun v j => j ∈ X v ∧ nat j = e (i v))
      ((h.number.digit (.var 0)).and (a.mark (.var 0) (upNum hi)))).congr
    exact fun _ _ => mem_real_iff.symm

end Idempotent_Ultrafilters.Universe.MixedDomain
