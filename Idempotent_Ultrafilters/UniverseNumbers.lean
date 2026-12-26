module

public import Idempotent_Ultrafilters.UniverseLift

/-! # Definable numerical functions and successor -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {k : ℕ} {M : Set V}

abbrev Number (M : Set V) {k : ℕ} (f : Env k → ℕ) := Term M (fun v => nat (f v))

theorem Term.weaken {x : Env k → V} (hx : Term M x) :
    Term M fun v : Env (k+1) => x (drop v) := hx.reindex Fin.succ

theorem first (M : Set V) (k : ℕ) : Term M (fun v : Env (k+1) => v 0) := Term.var M 0

theorem Term.num {x : Env k → V} (hx : Term M x) (h : TransitiveZF M) :
    Number M (fun v => Universe.num (x v)) := by
  apply Term.of_graph (fun _ _ => nat_mem_model h _)
  have e := hx.weaken.mem (Term.param h.infinity)
  apply ((e.and ((first M k).eq hx.weaken)).or
    (e.neg.and ((first M k).eq (Term.param (nat_mem_model h 0))))).congr
  intro v _
  change ((_ ∧ v 0 = x (drop v)) ∨ (_ ∧ v 0 = nat 0)) ↔ v 0 = nat (Universe.num (x (drop v)))
  by_cases hv : x (drop v) ∈ ZFSet.omega
  · simp only [hv,nat_num hv,true_and,not_true,false_and,or_false]
  · simp [hv,Universe.num]

theorem Number.lift {a : Env k → ℕ} (ha : Number M a) :
    Number M (fun v : Env (k+1) => a (drop v)) := Term.weaken ha

theorem Number.succ {a : Env k → ℕ} (ha : Number M a) (h : TransitiveZF M) :
    Number M fun v => a v + 1 := by
  apply Term.of_graph (fun _ _ => nat_mem_model h _)
  let f := first M (k+1)
  have ht := (f.mem (first M k).weaken).iff
    ((f.eq ha.weaken.weaken).or (f.mem ha.weaken.weaken))
  apply ht.all.congr
  intro v hv
  change (∀ z ∈ M, z ∈ v 0 ↔ z = nat (a (drop v)) ∨ z ∈ nat (a (drop v))) ↔
    v 0 = nat (a (drop v) + 1)
  simp only [nat_succ,← ZFSet.mem_insert_iff]
  exact ⟨fun he => h.extensionality (hv 0) (nat_mem_model h (_+1)) he,
    fun e z _ => by rw [e]⟩

theorem Number.seen {a b : Env k → ℕ} {x : Env k → V}
    (ha : Number M a) (hb : Number M b) (hx : Term M x) (h : TransitiveZF M) :
    Definable M (fun v => Universe.seen (x v) (a v) (b v)) :=
  (ha.pair hb h).mem hx

end Idempotent_Ultrafilters.Universe
