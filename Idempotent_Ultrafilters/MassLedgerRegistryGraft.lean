module

public import Idempotent_Ultrafilters.MassLedgerRegistryIndex
public import Idempotent_Ultrafilters.LawGraftNative

/-! # Adjoining a ground program to an arbitrary internal array of addresses -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Registry

open ForcingName Set Words Law.Orbit Circuit
open scoped Classical

variable {N : Set V}

set_option synthInstance.maxSize 512

open Layout

variable (h : TransitiveZF N) (A : Layout N) (b : V)

/-- Slot zero supplies the root test. The other slots refer to the addressed
layout or repeat the root layout with an offset of zero for a missing edge. -/
private noncomputable def key (n : ℕ) :=
  if n = 0 then block A else
    if readAt b (n-1) ∈ carrier h then leftPart (readAt b (n-1)) else block A

private noncomputable def offset (n : ℕ) :=
  if n = 0 then 0 else
    if readAt b (n-1) ∈ carrier h then num (rightPart (readAt b (n-1))) + 1 else 0

private theorem layouts (n : ℕ) : ∃ L : Layout N, block L = key h A b n := by
  unfold key
  split
  · exact ⟨A,rfl⟩
  split
  · rename_i e
    obtain ⟨L,i,_,eq⟩ := (index h _).mp e
    exact ⟨L,by rw [eq,address,leftPart_pair]⟩
  exact ⟨A,rfl⟩

private theorem child_address {L : Layout N} {n : ℕ}
    (eq : block L = key h A b (n+1)) (e : readAt b n ∈ carrier h) :
    readAt b n = address L (offset h b (n+1)-1) ∧ offset h b (n+1) ≠ 0 := by
  obtain ⟨J,i,_,p⟩ := (index h _).mp e
  simp only [key,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,ite_eq_left e] at eq
  rw [p,address,leftPart_pair] at eq
  have a : offset h b (n+1) = i+1 := by
    simp only [offset,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,ite_eq_left e]
    rw [p,address,rightPart_pair,num_nat]
  rw [a,Nat.add_sub_cancel,p,address,address,eq]
  exact ⟨rfl,i.succ_ne_zero⟩

private theorem coded {U : ℕ → Layout N} (mb : b ∈ N)
    (eq : ∀ n, block (U n) = key h A b n) : Graft.Coded N U (offset h b) := by
  have i := (first N 0).num h
  have x := (Term.param mb).readAt (back_term h i) h
  have k : Term N fun _ : Env 1 => block A :=
    (Term.param A.shape.inside).pair
      ((Term.param A.tests.inside).pair (Term.param A.directory.inside) h) h
  have u : Term N fun v : Env 1 => block (U (num (v 0))) := by
    simp only [eq,key]
    exact switch_term h i 0 k (Model.if_mem x (Term.param (mem h)) (x.leftPart h) k)
  constructor
  · apply omegaGraph_of_term h
    simpa only [block,leftPart_pair] using u.leftPart h
  · apply omegaGraph_of_term h
    simpa only [block,rightPart_pair,leftPart_pair] using (u.rightPart h).leftPart h
  · apply omegaGraph_of_term h
    simpa only [block,rightPart_pair] using (u.rightPart h).rightPart h
  · apply omegaGraph_of_term h
    exact branch (eq_term h i 0) (Layout.constant h 0)
      (branch (x.mem (Term.param (mem h))) (((x.rightPart h).num h).succ h) (Layout.constant h 0))
  · intro n p
    by_cases e : readAt b n ∈ carrier h
    · have a := (child_address h A b (eq _) e).1
      rw [a] at e
      exact (live h _ _).mp e
    simp [offset,e] at p

variable {b}

theorem graft (P : Program N) (mb : b ∈ N) :
    ∃ t : Member (carrier h), ((indexing h).term t).test = P.test 0 ∧
      ∀ j, ((indexing h).term t).child j =
        if e : readAt b j ∈ carrier h then some ((indexing h).term ⟨_,e⟩) else none := by
  let R := Graft.Native.layout h P
  choose U eq using layouts h R b
  obtain ⟨L,r,c⟩ := Graft.exists_layout h U _ (coded h R b mb eq)
  let t : Member (carrier h) := ⟨address L 0,(live h L 0).mpr L.shape.root⟩
  refine ⟨t,?_⟩
  rw [value h (x := t) (L := L) (i := 0) rfl,r]
  constructor
  · have a : address (U 0) 0 = address R 0 := by rw [address,eq]; rfl
    rw [(inject a).1]
    exact Graft.Native.test h P 0
  intro j
  rw [c]
  by_cases e : readAt b j ∈ carrier h
  · obtain ⟨a,p⟩ := child_address h R b (eq _) e
    rw [ite_eq_right p,dite_eq_left e,value h (x := ⟨_,e⟩) a]
  simp [offset,e]

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Registry
