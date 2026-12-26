module

public import Idempotent_Ultrafilters.InternalIdealCheck

/-! # The internal rule of all solutions with small endpoint errors

Bits apply both to the listed tests and to their derived section masks.
No preferred solution is selected. The unused binary code zero is removed
from both signed masks before testing membership of an error in the ideal.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Arrays

open ForcingName Set Binary Words

variable {M : Set V} {J : Mixed.Family} {I : Instance}

def Errors (J : Mixed.Family) (z : V) : Prop :=
  ∀ i, Accept J (range (labels z)) (sign (listed z i) (flag z i) \ {0}) ∧
    Accept J (range (labels z)) (sign (returns z i) (flag z i) \ {0})

def Sound (J : Mixed.Family) (S : Solution I) : Prop :=
  ∀ i, Accept J (range S.y) (numbers (signed (I.test i) (S.bit i))) ∧
    Accept J (range S.y) (numbers (signed (S.sharp i) (S.bit i)))

def rule (M : Set V) (J : Mixed.Family) : Family :=
  fun I S => record S ∈ M ∧ BooleanRange I ∧ Sound J S

theorem errors_iff (S : Solution I) : Errors J (record S) ↔ Sound J S := by
  simp only [Errors,Sound,labels_record,flag_eq,← numbers_eq,sign_mask,listed_eq,returns_eq]

theorem errors_def (h : TransitiveZF M) (mj : family J ∈ M)
    {k : ℕ} {x : Env k → V} (mx : Term M x) : Definable M fun v => Errors J (x v) := by
  unfold Errors
  apply allNat h
  have support := support_term h mx.weaken
  have i := (first M k).num h
  have flag := flag_test h mx.weaken i
  have z : RealTerm M (fun _ : Env (k+1) => {0}) :=
    Term.param (Two.finite_real h (finite_singleton 0))
  exact (accept_def h mj support (diffReal h (sign_term h
    (listed_term h mx.weaken i) flag) z)).and (accept_def h mj support (diffReal h
      (sign_term h (returns_term h mx.weaken i) flag) z))

theorem rule_internal (h : TransitiveZF M) (mj : family J ∈ M) :
    Internal M (rule M J) := by
  obtain ⟨P,mp,bound⟩ := record_bound h
  obtain ⟨R,mr,eq⟩ := ((valid_def h (first M 0)).and
    (errors_def h mj (first M 0))).separate h mp
  refine ⟨R,mr,fun z => ?_⟩
  rw [eq]
  constructor
  · rintro ⟨p,v,e⟩
    obtain ⟨I,S,b,rfl⟩ := v.solution h
    exact ⟨I,S,⟨h.transitive mp p,b,(errors_iff S).mp e⟩,rfl⟩
  · rintro ⟨I,S,⟨m,b,d⟩,rfl⟩
    exact ⟨bound I S m,valid_record M S b,(errors_iff S).mpr d⟩

theorem rule_occurs (h : TransitiveZF M) {A : Mask} {b : Bool} {Y : Set ℕ}
    (occ : Occurs (rule M J) A b Y) :
    Y ∈ reals M ∧ Accept J Y (numbers (signed A b)) := by
  obtain ⟨I,S,⟨m,_,d⟩,rfl,i,rfl,e⟩ := occ
  refine ⟨record_at h m 0,?_⟩
  rcases e with rfl|rfl
  · exact (d i).1
  · exact (d i).2

theorem rule_coherent (h : TransitiveZF M) (hj : EndpointIdeal M J) :
    Coherent (rule M J) := by
  intro A Y Z y z
  obtain ⟨my,neg⟩ := rule_occurs h y
  obtain ⟨mz,pos⟩ := rule_occurs h z
  have m := inter_mem_reals h my mz
  apply (hj.finite _ m).mp
  apply hj.downward _ (preimage_real h (high_mem h) m) _ (hj.union _ neg _ pos)
  intro n hn
  by_cases e : n ∈ numbers (signed A false)
  · exact Or.inr ⟨hn.2,fun d => e.2 d.2⟩
  exact Or.inl ⟨hn.1,e⟩

end Idempotent_Ultrafilters.Universe.Arrays
