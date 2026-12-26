module

public import Idempotent_Ultrafilters.UniverseLogic
public import Idempotent_Ultrafilters.UniverseTrace

/-! # Quantification over numbers and finite computations in set theory -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName
open scoped Classical

abbrev Env (k : ℕ) := Fin k → V

noncomputable def num (x : V) := if x ∈ ZFSet.omega then Function.invFun nat x else 0
noncomputable def decode := Function.invFun real

@[simp] theorem num_nat (k : ℕ) : num (nat k) = k := by
  rw [num,ite_eq_left (nat_mem_omega k),Function.leftInverse_invFun nat_inj]
@[simp] theorem decode_real (X : Set ℕ) : decode (real X) = X :=
  Function.leftInverse_invFun real_inj X

theorem nat_num {x : V} (hx : x ∈ ZFSet.omega) : nat (num x) = x := by
  obtain ⟨i,rfl⟩ := mem_omega.mp hx
  rw [num_nat]

theorem real_decode {x : V} (hx : x ⊆ ZFSet.omega) : real (decode x) = x := by
  obtain ⟨X,rfl⟩ := subset_omega_iff.mp hx
  rw [decode_real]

def drop {k : ℕ} (v : Env (k+1)) : Env k := fun i => v i.succ

variable {k : ℕ} {M : Set V}

@[simp] theorem drop_cons (a : V) (v : Env k) : drop (Fin.cons a v) = v := by
  funext i
  simp [drop]

theorem allNat (hM : TransitiveZF M) (P : Env k → ℕ → Prop)
    (h : Definable M (fun v : Env (k+1) => P (drop v) (num (v 0)))) :
    Definable M fun v => ∀ i, P v i := by
  refine h.all.congr fun v _ => ?_
  simp only [drop_cons,Fin.cons_zero]
  exact ⟨fun hp i => by simpa only [num_nat] using hp (nat i) (nat_mem_model hM i),
    fun hp x _ => hp (num x)⟩

theorem exNat (hM : TransitiveZF M) (P : Env k → ℕ → Prop)
    (h : Definable M (fun v : Env (k+1) => P (drop v) (num (v 0)))) :
    Definable M fun v => ∃ i, P v i := by
  refine h.ex.congr fun v _ => ?_
  simp only [drop_cons,Fin.cons_zero]
  exact ⟨fun ⟨x,_,hx⟩ => ⟨num x,hx⟩,
    fun ⟨i,hi⟩ => ⟨nat i,nat_mem_model hM i,by simpa only [num_nat]⟩⟩

end Idempotent_Ultrafilters.Universe
