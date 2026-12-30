module

public import Idempotent_Ultrafilters.FullTypeFilter

/-! # The trace of a type-two functional and relative ultrafilter addition -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.FullType

open ForcingName Higher.Lambda
open scoped Classical

noncomputable section

variable {M : Set V} {k : ℕ} {Γ Δ : Ctx} {σ τ : Ty}


open CoreSearch

variable {u x : V} {W : Mixed.Family}

def shifted : Expr [N,R,F] R :=
  .lam (.app (.var (.succ (.succ .zero))) (CoreSearch.add (.var .zero) (.var (.succ .zero))))

def trace : Expr [R,F] R := .lam (.app (.var (.succ (.succ .zero))) shifted)

def idempotent : Form [F] :=
  let f : Expr [R,F] F := .var (.succ .zero)
  .all R ((Higher.Lambda.mem f input).iff (Higher.Lambda.mem f trace))

def nuf : Form [] := .ex F free
def iuf : Form [] := .ex F (.and free idempotent)
def implication : Form [] := .imp nuf iuf

theorem implication_unindexed : implication.Unindexed := by
  have z : free.Unindexed := freeness_unindexed _
  refine ⟨z,z,?_⟩
  simp only [idempotent,Form.iff,Higher.Lambda.mem,input,trace,shifted,
    CoreSearch.add,inc,Form.Unindexed,Higher.Lambda.Term.Unindexed,true_and]

theorem zeros_shifted (h : TransitiveZF M) (hu : u ∈ dom M F) (hx : x ∈ dom M R)
    (n : ℕ) :
    zeros (eval M shifted (push (oneEnv u x) N (nat n))) = {m | m+n ∈ zeros x} := by
  ext m
  have a : nat n ∈ dom M N := nat_mem_omega _
  have b : nat m ∈ dom M N := nat_mem_omega _
  have r := (oneValid hu hx).push a
  simp only [zeros,Set.mem_ofPred_eq,shifted,beta h r _ b]
  rw [eval,eval_add h (r.push b)]
  simp only [eval,push,oneEnv,num_nat]

theorem zeros_trace (h : TransitiveZF M) (hu : u ∈ dom M F) (v : Represents M u W)
    (hx : x ∈ dom M R) :
    zeros (eval M trace (oneEnv u x)) = {n | {m | m+n ∈ zeros x} ∈ W} := by
  ext n
  have a : nat n ∈ dom M N := nat_mem_omega _
  have r := oneValid hu hx
  change val (eval M trace (oneEnv u x)) (nat n) = nat 0 ↔ _
  rw [trace,beta h r _ a]
  exact (v _ (typed h (r.push a) shifted)).trans (by rw [zeros_shifted h hu hx]; rfl)

theorem sat_idempotent (h : TransitiveZF M) (hu : u ∈ dom M F) (v : Represents M u W) :
    sat M idempotent (push nil F u) ↔ Mixed.IdempotentOn (reals M) W := by
  have e (x : V) (hx : x ∈ dom M R) :
      sat M ((Higher.Lambda.mem (.var (.succ .zero)) input).iff
        (Higher.Lambda.mem (.var (.succ .zero)) trace)) (oneEnv u x) ↔
        (zeros x ∈ W ↔ {n | {m | m+n ∈ zeros x} ∈ W} ∈ W) := by
    rw [sat_iff]
    change (val u x = nat 0 ↔ val u (eval M trace (oneEnv u x)) = nat 0) ↔ _
    rw [v x hx,v _ (typed h (oneValid hu hx) trace),zeros_trace h hu v hx]
  constructor
  · intro i A ha
    have t := code_mem h ha
    have b := (e _ t).mp (i _ t)
    rwa [zeros_code] at b
  · exact fun i x hx => (e _ hx).mpr (i _ (zeros_real h hx))

theorem sat_nuf (h : TransitiveZF M) : sat M nuf nil ↔ HasFree M := by
  constructor
  · rintro ⟨u,hu,a⟩
    exact ⟨_,read_mem h hu,read_free h hu a⟩
  · rintro ⟨W,m,a⟩
    exact ⟨_,test_mem h m,realizes_free h m a⟩

theorem sat_iuf (h : TransitiveZF M) : sat M iuf nil ↔ HasIdempotent M := by
  constructor
  · rintro ⟨u,hu,a,b⟩
    exact ⟨_,read_mem h hu,read_free h hu a,(sat_idempotent h hu (represents_read h hu a)).mp b⟩
  · rintro ⟨W,m,a,b⟩
    exact ⟨_,test_mem h m,realizes_free h m a,
      (sat_idempotent h (test_mem h m) (represents_test M W)).mpr b⟩

end

end Idempotent_Ultrafilters.Universe.FullType
