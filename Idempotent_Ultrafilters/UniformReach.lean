module

public import Idempotent_Ultrafilters.UniformSteps

/-! # Finite certificates for membership of the selected filter -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Board
variable {A B p U X H : V}

namespace Schedule
variable (L : Schedule M) {r s : V} {n : ℕ}

def Record (X b : V) (n : ℕ) (t : V) :=
  ZFSet.pair (nat 0) L.p ∈ t ∧
    ∀ i : ℕ, ∀ u ∈ L.A, ZFSet.pair (nat i) u ∈ t →
      (i = n → b ⊆ u) ∧
      (i < n → ∃ v ∈ L.A, L.Step X i u v ∧ ZFSet.pair (nat (i+1)) v ∈ t)

def Reaches (X b : V) := ∃ n : ℕ, ∃ t ∈ M, L.Record X b n t

theorem record_def (h : TransitiveZF M) {k : ℕ} {x b t : Env k → V} {a : Env k → ℕ}
    (hx : Term M x) (hb : Term M b) (ha : Number M a) (ht : Term M t) :
    Definable M (fun v => L.Record (x v) (b v) (a v) (t v)) := by
  unfold Record
  apply (ht.relation (Term.param (nat_mem_model h 0))
    (Term.param (h.transitive L.hA L.hp)) h).and
  apply allNat h
  apply Tower.ball h (Term.param L.hA)
  have i := ((first M k).num h).lift
  have u := first M (k+1)
  apply (ht.weaken.weaken.relation i u h).imp
  apply Definable.and
  · exact ((i.eq ha.lift.lift).congr fun _ _ => nat_inj.eq_iff).imp
      (subset_test h hb.weaken.weaken u)
  apply Definable.imp
  · exact (i.mem ha.lift.lift).congr fun _ _ => nat_mem
  apply Tower.bex h (Term.param L.hA)
  have y := first M (k+2)
  exact (L.step_def h hx.weaken.weaken.weaken i.lift u.weaken y).and
    (ht.weaken.weaken.weaken.relation (Number.succ i.lift h) y h)

theorem reach_def (h : TransitiveZF M) {k : ℕ} {x b : Env k → V}
    (hx : Term M x) (hb : Term M b) : Definable M (fun v => L.Reaches (x v) (b v)) := by
  unfold Reaches
  apply exNat h
  apply (L.record_def h hx.weaken.weaken hb.weaken.weaken ((first M k).num h).lift
    (first M (k+1))).ex.congr
  intro v _
  simp only [drop_cons,Fin.cons_zero]

theorem reach_iff (h : TransitiveZF M) {f : ℕ → V} (hz : f 0 = L.p)
    (hg : ∀ i, L.Good X (f i)) (hf : ∀ i, L.Step X i (f i) (f (i+1))) (b : V) :
    L.Reaches X b ↔ ∃ n, b ⊆ f n := by
  have mem (i : ℕ) := L.good_mem (hg i)
  constructor
  · rintro ⟨n,t,_,ht,hr⟩
    have pair (i : ℕ) (hi : i ≤ n) : ZFSet.pair (nat i) (f i) ∈ t := by
      induction i with
      | zero => rwa [hz]
      | succ i ih =>
        obtain ⟨x,_,hx,hm⟩ := (hr i _ (mem i) (ih (Nat.le_of_succ_le hi))).2 hi
        rwa [L.unique (hf i) hx]
    exact ⟨n,(hr n _ (mem n) (pair n le_rfl)).1 rfl⟩
  · rintro ⟨n,he⟩
    obtain ⟨t,ht,et⟩ := finite_orbit h (fun i => h.transitive L.hA (mem i)) (n+1)
    refine ⟨n,t,ht,(et _ _).mpr ⟨Nat.zero_lt_succ _,hz.symm⟩,?_⟩
    intro i u _ e
    obtain ⟨_,rfl⟩ := (et i u).mp e
    exact ⟨fun eq => eq.symm ▸ he,fun hi =>
      ⟨_,mem (i+1),hf i,(et _ _).mpr ⟨Nat.succ_lt_succ hi,rfl⟩⟩⟩

end Schedule

end Board

end Idempotent_Ultrafilters.Universe
