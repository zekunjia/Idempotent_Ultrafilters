module

public import Idempotent_Ultrafilters.SampleBoard

/-! # Truth conditions for the finite filter tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Board

open ForcingName Set

variable {B W : Set V} {I : Type} [Preorder I] {S : Site B I} {N : SampleNames S} {D : Board N} {H : Set I} {b : Bool} {A R U : Set ℕ}

open SampleNames (Hit)

def agrees (D : Board N) (H : Set I) (j m : ℕ) : Prop :=
  Hit S H N.yes (D.label j) ↔ m ∈ N.row H (D.label j)

theorem generic (h : TransitiveZF B) (e : D.diagram.Pass b A R U) :
    S.GroundGeneric (D.p '' U) := by
  apply S.generic_of_hits h
  · rintro _ q ⟨i,hi,rfl⟩ le
    obtain ⟨j,rfl⟩ := D.onto q
    exact ⟨j,(e.2.1 i j hi).1 le,rfl⟩
  · rintro _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
    exact (e.2.1 i j hi).2 hj
  · intro t mt ht
    obtain ⟨n,hnt⟩ := D.refines t mt ht
    obtain ⟨i,hi,hni⟩ := e.1 n
    exact ⟨_,⟨i,hi,rfl⟩,hnt _ hni⟩

theorem mask_iff (h : TransitiveZF B) (hg : S.GroundGeneric H) (D : Board N)
    (b : Bool) (j : ℕ) :
    (∃ i, D.p i ∈ H ∧ D.diagram.mask b i j) ↔
      (j ∈ N.row H D.maskLabel ↔ b = true) := by
  rw [SampleNames.row, mem_ofPred_eq, ← hg.says_region h N.rows_mem
    (ordered_mem h (h.transitive N.labels_mem D.mask_mem) (nat_mem_model h j)) b]
  constructor
  · rintro ⟨i,m,e⟩
    exact ⟨_,m,e⟩
  · rintro ⟨p,m,e⟩
    obtain ⟨i,rfl⟩ := D.onto p
    exact ⟨i,m,e⟩

theorem row_iff (h : TransitiveZF B) (hg : S.GroundGeneric H) (D : Board N)
    (b : Bool) (j m : ℕ) :
    (∃ i, D.p i ∈ H ∧ D.diagram.row b i j m) ↔ (D.agrees H j m ↔ b = true) := by
  have mj := h.transitive N.labels_mem (D.entry j)
  have mm := ordered_mem h mj (nat_mem_model h m)
  have yes := hg.says_region h N.yes_mem mj
  have row := hg.says_region h N.rows_mem mm
  constructor
  · rintro ⟨i,hi,a,c,eq,u,v⟩
    have ea := (yes a).mp ⟨_,hi,u⟩
    have ec := (row c).mp ⟨_,hi,v⟩
    unfold agrees SampleNames.row
    rw [mem_ofPred_eq,ea,ec,← eq]
    cases a <;> cases c <;> simp
  · intro pass
    obtain ⟨a,p,hp,ep⟩ := hg.says_total h (S.region_mem h N.yes_mem mj)
    obtain ⟨c,q,hq,eq⟩ := hg.says_total h (S.region_mem h N.rows_mem mm)
    obtain ⟨r,hr,rp,rq⟩ := hg.1.common hp hq
    obtain ⟨i,rfl⟩ := D.onto r
    refine ⟨i,hr,a,c,?_,S.says_mono rp ep,S.says_mono rq eq⟩
    rw [← pass,agrees,SampleNames.row,mem_ofPred_eq,(yes a).mp ⟨_,hp,ep⟩,
      (row c).mp ⟨_,hq,eq⟩]
    cases a <;> cases c <;> simp

end Idempotent_Ultrafilters.Universe.Sample.Board
