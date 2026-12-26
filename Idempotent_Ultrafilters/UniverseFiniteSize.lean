module

public import Idempotent_Ultrafilters.UniverseReadAt
public import Mathlib.Data.Set.Card

/-!
# Finite cardinalities in transitive universes

Finite cardinalities are read from bijective enumerations by initial
segments of the naturals. The function is total, with value zero on
infinite sets, in agreement with the natural-valued cardinality of a set.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {x y : V}

noncomputable def vsize (x : V) : ℕ := {z | z ∈ x}.ncard

@[simp] theorem vsize_empty : vsize ∅ = 0 := by simp [vsize]

@[simp] theorem vsize_nat (n : ℕ) : vsize (nat n) = n :=
  Set.ncard_eq_of_bijective (fun i _ => nat i)
    (fun _ h => by obtain ⟨i,hi,e⟩ := mem_nat_iff.mp h; exact ⟨i,hi,e⟩)
    (fun _ hi => nat_mem.mpr hi) (fun _ _ _ _ e => nat_inj e)

theorem vsize_infinite (hx : ¬ FiniteV x) : vsize x = 0 := Set.Infinite.ncard hx

theorem vsize_pos (hx : FiniteV x) (hne : ∃ z, z ∈ x) : 0 < vsize x :=
  (Set.ncard_pos hx).mpr hne

theorem vsize_mono (hy : FiniteV y) (sub : x ⊆ y) : vsize x ≤ vsize y :=
  Set.ncard_le_ncard (fun _ hz => sub hz) hy

private theorem members_union (x y : V) :
    {z | z ∈ x ∪ y} = {z | z ∈ x} ∪ {z | z ∈ y} :=
  Set.ext fun _ => ZFSet.mem_union

theorem vsize_union (hx : FiniteV x) (hy : FiniteV y) (d : ∀ z ∈ x, z ∉ y) :
    vsize (x ∪ y) = vsize x + vsize y := by
  rw [vsize,members_union]
  exact Set.ncard_union_eq (Set.disjoint_left.mpr fun {_} hz => d _ hz) hx hy

theorem vsize_union_le (x y : V) : vsize (x ∪ y) ≤ vsize x + vsize y := by
  rw [vsize,members_union]
  exact Set.ncard_union_le _ _

theorem vsize_insert (hx : FiniteV x) {a : V} (ha : a ∉ x) :
    vsize (insert a x) = vsize x + 1 := by
  have e : {z | z ∈ Insert.insert a x} = insert a {z | z ∈ x} := by ext; simp
  rw [vsize,e]
  exact Set.ncard_insert_of_notMem ha hx

/-- The first n readings list every member exactly once. -/
def Enumerates (x : V) (n : ℕ) (f : V) : Prop :=
  (∀ z ∈ x, ∃ i < n, readAt f i = z) ∧
  (∀ i < n, readAt f i ∈ x) ∧
  ∀ i < n, ∀ j < n, readAt f i = readAt f j → i = j

theorem Enumerates.size {n : ℕ} {f : V} (e : Enumerates x n f) : vsize x = n :=
  Set.ncard_eq_of_bijective (fun i _ => readAt f i)
    (fun _ h => by obtain ⟨i,hi,a⟩ := e.1 _ h; exact ⟨i,hi,a⟩)
    (fun _ h => e.2.1 _ h) (fun i j hi hj => e.2.2 i hi j hj)

theorem FiniteV.enumeration (hf : FiniteV x) (h : TransitiveZF M) (hx : x ∈ M) :
    ∃ f ∈ M, Enumerates x (vsize x) f := by
  obtain ⟨n,u,inj,onto⟩ := Set.Finite.fin_param hf
  have mem (i : Fin n) : u i ∈ x := by
    change u i ∈ {z | z ∈ x}
    rw [← onto]
    exact ⟨i,rfl⟩
  let g (i : Fin n) := ZFSet.pair (nat i.val) (u i)
  obtain ⟨f,hf,ef⟩ := finite_collection h (finite_range g)
    (by rintro _ ⟨i,rfl⟩; exact ordered_mem h (nat_mem_model h _) (h.transitive hx (mem i)))
  let s (i : ℕ) := if hi : i < n then u ⟨i,hi⟩ else ∅
  have sub : f ⊆ omegaGraph s := by
    intro z hz
    obtain ⟨i,rfl⟩ := (ef _).mp hz
    exact pair_mem_omegaGraph.mpr (dite_eq_left i.isLt)
  have fn : Functional f := fun _ _ _ a b => Diagonal.functional s (sub a) (sub b)
  have value (i : ℕ) (hi : i < n) : readAt f i = u ⟨i,hi⟩ := by
    rw [readAt,checkedGraph,ite_eq_left fn]
    exact fn.apply_eq ((ef _).mpr ⟨⟨i,hi⟩,rfl⟩)
  have e : Enumerates x n f := by
    refine ⟨?_,fun i hi => (value i hi).symm ▸ mem _,?_⟩
    · intro z hz
      obtain ⟨i,rfl⟩ : z ∈ range u := by rw [onto]; exact hz
      exact ⟨i,i.isLt,value i i.isLt⟩
    · intro i hi j hj eq
      rw [value _ hi,value _ hj] at eq
      exact congrArg Fin.val (inj eq)
  exact ⟨f,hf,e.size.symm ▸ e⟩

variable {k : ℕ} {a f : Env k → V} {n : Env k → ℕ}

theorem enumerates_def (h : TransitiveZF M) (ha : Term M a) (hn : Number M n) (hf : Term M f) :
    Definable M (fun v => Enumerates (a v) (n v) (f v)) := by
  unfold Enumerates
  have i := (first M k).num h
  have j := (first M (k+1)).num h
  apply Definable.and
  · apply Tower.ball h ha
    apply exNat h
    exact ((j.mem hn.lift.lift).congr fun _ _ => nat_mem).and
      ((hf.weaken.weaken.readAt j h).eq (first M k).weaken)
  apply Definable.and
  · apply allNat h
    exact ((i.mem hn.lift).congr fun _ _ => nat_mem).imp ((hf.weaken.readAt i h).mem ha.weaken)
  apply allNat h
  apply ((i.mem hn.lift).congr fun _ _ => nat_mem).imp
  apply allNat h
  have t := hf.weaken.weaken
  exact ((j.mem hn.lift.lift).congr fun _ _ => nat_mem).imp
    (((t.readAt i.lift h).eq (t.readAt j h)).imp
      ((i.lift.eq j).congr fun _ _ => nat_inj.eq_iff))

theorem vsize_eq_def (h : TransitiveZF M) (ha : Term M a) (hn : Number M n) :
    Definable M (fun v => vsize (a v) = n v) := by
  have e : Definable M (fun v => ∃ g ∈ M, Enumerates (a v) (n v) g) := by
    apply Hierarchy.exValue
    exact enumerates_def h ha.weaken hn.lift (first M k)
  have z : Number M (fun _ : Env k => 0) := Term.param (nat_mem_model h 0)
  apply (e.or ((finiteV_def h ha).neg.and
    ((z.eq hn).congr (Q := fun v => 0 = n v) fun _ _ => nat_inj.eq_iff))).congr
  intro v hv
  constructor
  · rintro (⟨_,_,p⟩|⟨inf,eq⟩)
    · exact p.size
    · exact (vsize_infinite inf).trans eq
  · intro eq
    by_cases fin : FiniteV (a v)
    · rw [← eq]
      exact Or.inl (fin.enumeration h (ha.closed _ hv))
    · exact Or.inr ⟨fin,(vsize_infinite fin).symm.trans eq⟩

theorem vsize_term (h : TransitiveZF M) {x : Env k → V} (hx : Term M x) :
    Number M fun v => vsize (x v) := by
  apply Term.of_graph (fun _ _ => nat_mem_model h _)
  have z := first M k
  apply ((z.mem (Term.param h.infinity)).and (vsize_eq_def h hx.weaken (z.num h))).congr
  intro v _
  change v 0 ∈ ZFSet.omega ∧ vsize (x (drop v)) = num (v 0) ↔ v 0 = nat (vsize (x (drop v)))
  constructor
  · rintro ⟨hv,eq⟩
    exact (nat_num hv).symm.trans (congrArg nat eq.symm)
  · intro eq
    rw [eq,num_nat]
    exact ⟨nat_mem_omega _,rfl⟩

end Idempotent_Ultrafilters.Universe
