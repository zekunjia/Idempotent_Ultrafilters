module

public import Idempotent_Ultrafilters.Extension

/-!
# Natural numbers, reals and families in transitive models

The external codes are built at the same universe level as the names.
The power set of ω inside a transitive model consists of precisely the
real codes that belong to the model, not necessarily all external reals.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {i j n : ℕ} {x : ZFSet.{0}} {X Y : Set ℕ} {W V : Set (Set ℕ)}
    {M : Set ZFSet.{0}}

noncomputable def nat (n : ℕ) : ZFSet.{0} := ZFSet.mk (PSet.ofNat n)

theorem nat_zero : nat 0 = ∅ := rfl

theorem nat_succ (n : ℕ) : nat (n+1) = insert (nat n) (nat n) := rfl

theorem mem_nat_iff : x ∈ nat j ↔ ∃ i < j, nat i = x := by
  induction j with
  | zero => simp [nat_zero]
  | succ j ih =>
    rw [nat_succ, ZFSet.mem_insert_iff, ih]
    constructor
    · rintro (rfl | ⟨i,hi,rfl⟩)
      · exact ⟨j,Nat.lt_succ_self _,rfl⟩
      · exact ⟨i,Nat.lt_succ_of_lt hi,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | h
      · exact Or.inl rfl
      · exact Or.inr ⟨i,h,rfl⟩

theorem nat_inj : Function.Injective nat := by
  intro i j e
  rcases lt_trichotomy i j with h | h | h
  · exact (ZFSet.mem_irrefl (nat j) (mem_nat_iff.mpr ⟨i,h,e⟩)).elim
  · exact h
  · exact (ZFSet.mem_irrefl (nat i) (mem_nat_iff.mpr ⟨j,h,e.symm⟩)).elim

@[simp] theorem nat_mem : nat i ∈ nat j ↔ i < j := by
  rw [mem_nat_iff]
  exact ⟨fun ⟨k,h,e⟩ => nat_inj e ▸ h,fun h => ⟨i,h,rfl⟩⟩

@[simp] theorem nat_mem_omega (n : ℕ) : nat n ∈ ZFSet.omega := by
  induction n with
  | zero => exact ZFSet.omega_zero
  | succ n h => exact ZFSet.omega_succ h

theorem mem_omega : x ∈ ZFSet.omega ↔ ∃ n, nat n = x := by
  constructor
  · refine Quotient.inductionOn x ?_
    rintro p ⟨⟨n⟩,h⟩
    exact ⟨n,(ZFSet.sound h).symm⟩
  · rintro ⟨n,rfl⟩
    exact nat_mem_omega n

theorem nat_mem_model (h : TransitiveZF M) (n : ℕ) : nat n ∈ M :=
  h.transitive h.infinity (nat_mem_omega n)

noncomputable def real (X : Set ℕ) : ZFSet.{0} := ZFSet.range fun n : X => nat n.val

theorem mem_real_iff : x ∈ real X ↔ ∃ n ∈ X, nat n = x := by
  rw [real, ZFSet.mem_range]
  exact ⟨fun ⟨n,e⟩ => ⟨n.val,n.property,e⟩,fun ⟨n,h,e⟩ => ⟨⟨n,h⟩,e⟩⟩

@[simp] theorem mem_real : nat n ∈ real X ↔ n ∈ X := by
  rw [mem_real_iff]
  exact ⟨fun ⟨k,h,e⟩ => nat_inj e ▸ h,fun h => ⟨n,h,rfl⟩⟩

theorem real_inj : Function.Injective real := by
  intro X Y e
  ext n
  rw [← mem_real,e,mem_real]

theorem real_subset_omega (X : Set ℕ) : real X ⊆ ZFSet.omega := by
  intro a ha
  obtain ⟨n,_,rfl⟩ := mem_real_iff.mp ha
  exact nat_mem_omega n

theorem subset_omega_iff : x ⊆ ZFSet.omega ↔ ∃ X, real X = x := by
  constructor
  · intro h
    refine ⟨{n | nat n ∈ x},ZFSet.ext fun a => ?_⟩
    rw [mem_real_iff]
    constructor
    · rintro ⟨n,hn,rfl⟩
      exact hn
    · intro ha
      obtain ⟨n,rfl⟩ := mem_omega.mp (h ha)
      exact ⟨n,ha,rfl⟩
  · rintro ⟨X,rfl⟩
    exact real_subset_omega X

noncomputable def family (W : Set (Set ℕ)) : ZFSet.{0} :=
  ZFSet.range fun X : W => real X.val

theorem mem_family_iff : x ∈ family W ↔ ∃ X ∈ W, real X = x := by
  rw [family, ZFSet.mem_range]
  exact ⟨fun ⟨X,e⟩ => ⟨X.val,X.property,e⟩,fun ⟨X,h,e⟩ => ⟨⟨X,h⟩,e⟩⟩

@[simp] theorem mem_family : real X ∈ family W ↔ X ∈ W := by
  rw [mem_family_iff]
  exact ⟨fun ⟨Y,h,e⟩ => real_inj e ▸ h,fun h => ⟨X,h,rfl⟩⟩

theorem family_inj : Function.Injective family := by
  intro W V e
  ext X
  rw [← mem_family,e,mem_family]

def reals (M : Set ZFSet.{0}) : Set (Set ℕ) := {X | real X ∈ M}

theorem mem_reals : X ∈ reals M ↔ real X ∈ M := Iff.rfl

theorem mem_internal_power : x ∈ family (reals M) ↔ x ∈ M ∧ x ⊆ ZFSet.omega := by
  rw [mem_family_iff,subset_omega_iff]
  constructor
  · rintro ⟨X,hX,rfl⟩
    exact ⟨hX,X,rfl⟩
  · rintro ⟨h, X,rfl⟩
    exact ⟨X,h,rfl⟩

theorem reals_mem (h : TransitiveZF M) : family (reals M) ∈ M := by
  obtain ⟨t,ht,he⟩ := h.power _ h.infinity
  have e : family (reals M) = t := ZFSet.ext fun x => mem_internal_power.trans (he x).symm
  rwa [e]

end Idempotent_Ultrafilters.Universe
