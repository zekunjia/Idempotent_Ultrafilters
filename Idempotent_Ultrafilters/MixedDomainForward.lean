module

public import Idempotent_Ultrafilters.MixedDomainForwardBase
public import Idempotent_Ultrafilters.RelativeLOperations

/-!
# From mixed definability to membership definability over one domain

The domain is only assumed transitive, with the specified two sorts and
the graphs of addition and multiplication available as definitions.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.MixedDomain

open scoped Classical

variable {Y : V} {S W A : Mixed.Family}

private theorem projection {M : Set V} (empty : ∅ ∈ M) {k : ℕ} {P : V → Prop}
    {f : V → V} (e : ∀ x, f x = if P x then x else ∅)
    (d : Definable M (fun v : Env (k+1) => P (v 0))) :
    Term M (fun v : Env (k+1) => f (v 0)) := by
  apply Term.of_graph
  · intro v hv
    rw [e]
    split
    · exact hv 0
    · exact empty
  have b := d.reindex Fin.succ
  have r := first M (k+1)
  apply ((b.and (r.eq (first M k).weaken)).or (b.neg.and (r.eq (Term.param empty)))).congr
  intro v _
  change ((P (v 1) ∧ v 0 = v 1) ∨ (¬ P (v 1) ∧ v 0 = ∅)) ↔ v 0 = f (v 1)
  by_cases h : P (v 1) <;> simp [e,h]

theorem arithmetic (numbers : ∀ n, nat n ∈ Y) (om : ZFSet.omega ∈ Y)
    (add : Definable {z | z ∈ Y} (fun v : Env 3 =>
      ∃ i j, v 0 = nat i ∧ v 1 = nat j ∧ v 2 = nat (i+j)))
    (mul : Definable {z | z ∈ Y} (fun v : Env 3 =>
      ∃ i j, v 0 = nat i ∧ v 1 = nat j ∧ v 2 = nat (i*j)))
    (tr : Y.IsTransitive) : Arithmetic {z | z ∈ Y} := by
  have empty : (∅ : V) ∈ Y := numbers 0
  refine ⟨numbers,arithmetic_op numbers add,arithmetic_op numbers mul,?_,?_⟩
  · intro k
    refine projection (f := fun x => nat (num x)) (P := fun x => x ∈ ZFSet.omega)
      empty ?_ ((first _ k).mem (Term.param om))
    intro x
    by_cases h : x ∈ ZFSet.omega
    · rw [nat_num h,ite_eq_left h]
    · simp [h,num,nat_zero]
  · intro k
    refine projection (f := fun x => real (asReal x)) (P := fun x => x ⊆ ZFSet.omega)
      empty ?_ (RelativeL.subset_def tr (first _ k) (Term.param om))
    intro x
    by_cases h : x ⊆ ZFSet.omega
    · simp [h,asReal,real_decode h]
    · simp [h,asReal]

theorem forward (realSort : ∀ x, x ∈ Y ∧ x ⊆ ZFSet.omega ↔ ∃ X ∈ S, real X = x)
    (numbers : ∀ n, nat n ∈ Y) (om : ZFSet.omega ∈ Y) (w : family W ∈ Y)
    (add : Definable {z | z ∈ Y} (fun v : Env 3 =>
      ∃ i j, v 0 = nat i ∧ v 1 = nat j ∧ v 2 = nat (i+j)))
    (mul : Definable {z | z ∈ Y} (fun v : Env 3 =>
      ∃ i j, v 0 = nat i ∧ v 1 = nat j ∧ v 2 = nat (i*j)))
    (tr : Y.IsTransitive) (d : Mixed.DefinableOn S W A) :
    RelativeL.Defines Y (family A) := by
  let M : Set V := {z | z ∈ Y}
  have sorts : S = reals M := by
    apply family_inj
    exact ZFSet.ext fun x => mem_family_iff.trans ((realSort x).symm.trans mem_internal_power.symm)
  subst S
  apply RelativeL.mem_step.mp
  apply RelativeL.of_definable
  · intro x hx
    obtain ⟨X,hX,rfl⟩ := mem_family_iff.mp hx
    exact d.subset hX
  obtain ⟨n,r,φ,c,b,hb,rfl⟩ := d
  have h := arithmetic numbers om add mul tr
  have e := translate (k := 1) (a := fun _ => c) (b := fun v => Mixed.push (asReal (v 0)) b)
    h w (fun i => Term.param (h.numbers (c i))) (by
      intro i
      cases i using Fin.cases with
      | zero => exact h.set 0
      | succ j =>
        simp only [Mixed.push,Fin.cons_succ]
        exact Term.param (mem_reals.mp (hb j))) φ
  apply ((RelativeL.subset_def tr (first M 0) (Term.param om)).and e).congr
  intro v hv
  rw [mem_family_iff]
  constructor
  · rintro ⟨sub,hφ⟩
    obtain ⟨X,hX,he⟩ := (realSort _).mp ⟨hv 0,sub⟩
    rw [← he,asReal_real] at hφ
    exact ⟨X,⟨hX,hφ⟩,he⟩
  · rintro ⟨X,⟨_,hφ⟩,he⟩
    rw [← he,asReal_real]
    exact ⟨real_subset_omega _,hφ⟩

end Idempotent_Ultrafilters.Universe.MixedDomain
