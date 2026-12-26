module

public import Idempotent_Ultrafilters.UniverseRecursion
public import Idempotent_Ultrafilters.MixedRelative

/-! # Guarding set variables by the internal power set -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName
open scoped Classical

variable {k : ℕ} {M : Set V}

noncomputable def asReal (x : V) := if x ⊆ ZFSet.omega then decode x else ∅

@[simp] theorem asReal_real (X : Set ℕ) : asReal (real X) = X := by
  rw [asReal,ite_eq_left (real_subset_omega X),decode_real]

@[simp] theorem real_empty : real ∅ = ∅ := by
  ext
  simp [mem_real_iff]

abbrev RealTerm (M : Set V) {k : ℕ} (f : Env k → Set ℕ) :=
  Term M fun v => real (f v)

theorem Term.toReal {x : Env k → V} (hx : Term M x) (h : TransitiveZF M) :
    RealTerm M (fun v => asReal (x v)) := by
  apply Term.of_graph
  · intro v hv
    change real (asReal (x v)) ∈ M
    by_cases e : x v ⊆ ZFSet.omega
    · rw [asReal,ite_eq_left e,real_decode e]
      exact hx.closed _ hv
    · simpa [asReal,e] using h.empty
  have e := hx.weaken.mem (Term.param (reals_mem h))
  apply ((e.and ((first M k).eq hx.weaken)).or
    (e.neg.and ((first M k).eq (Term.param h.empty)))).congr
  intro v hv
  change ((_ ∧ v 0 = x (drop v)) ∨ (_ ∧ v 0 = ∅)) ↔ v 0 = real (asReal (x (drop v)))
  have hm : x (drop v) ∈ M := hx.closed _ (fun i => hv i.succ)
  by_cases hs : x (drop v) ⊆ ZFSet.omega
  · simp [mem_internal_power,hs,hm,asReal,real_decode hs]
  · simp [mem_internal_power,hs,hm,asReal]

theorem exReal (h : TransitiveZF M) (P : Env k → Set ℕ → Prop)
    (hp : Definable M (fun v : Env (k+1) => P (drop v) (asReal (v 0)))) :
    Definable M fun v => ∃ X ∈ reals M, P v X := by
  apply (((first M k).mem (Term.param (reals_mem h))).and hp).ex.congr
  intro v _
  simp only [drop_cons,Fin.cons_zero,mem_family_iff]
  constructor
  · rintro ⟨_,_,⟨X,hX,rfl⟩,he⟩
    exact ⟨X,hX,by rwa [asReal_real] at he⟩
  · rintro ⟨X,hX,he⟩
    exact ⟨real X,hX,⟨X,hX,rfl⟩,by rwa [asReal_real]⟩

end Idempotent_Ultrafilters.Universe
