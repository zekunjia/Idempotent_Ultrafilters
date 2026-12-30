module

public import Idempotent_Ultrafilters.FullTypeSchemes
public import Idempotent_Ultrafilters.UniverseAbstract
public import Idempotent_Ultrafilters.UniverseTransfer
public import Idempotent_Ultrafilters.LambdaCoreFree

/-! # Translation between internal reals and finite-type functionals -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.FullType

open ForcingName Higher.Lambda
open scoped Classical

noncomputable section

variable {M : Set V} {k : ℕ} {Γ Δ : Ctx} {σ τ : Ty}


variable {ρ : Values Γ} {x y u : V} {A : Set ℕ} {W : Mixed.Family}

def zeros (x : V) : Set ℕ := {i | val x (nat i) = nat 0}

theorem zeros_term (h : TransitiveZF M) {f : Env k → V} (t : Term M f) :
    RealTerm M (fun v => zeros (f v)) :=
  realAbstraction h (fun v i => val (f v) (nat i) = nat 0)
    ((val_term h t.weaken ((first M k).num h)).eq (Term.param (nat_mem_model h 0)))

theorem zeros_real (h : TransitiveZF M) (hx : x ∈ dom M R) : zeros x ∈ reals M :=
  (zeros_term h (Term.param (n := 0) ((arrow_iff.mp hx).1.1))).closed
    Fin.elim0 (fun i => Fin.elim0 i)

def code (M : Set V) (a : V) := build M N N (fun x => indicator (x ∈ a))

theorem code_term (h : TransitiveZF M) {f : Env k → V} (t : Term M f) :
    Term M (fun v => code M (f v)) :=
  build_term h N N (fun v x => indicator (x ∈ f v))
    (indicator_term h ((first M k).mem t.weaken))

theorem code_mem (h : TransitiveZF M) (a : A ∈ reals M) : code M (real A) ∈ dom M R :=
  build_arrow h (indicator_term h ((first M 0).mem (Term.param (mem_reals.mp a))))
    (fun _ _ => indicator_mem _)

theorem code_at (M : Set V) (A : Set ℕ) (i : ℕ) :
    val (code M (real A)) (nat i) = indicator (i ∈ A) := by
  unfold code
  rw [build_apply (M := M) (σ := N) (τ := N) (F := fun x => indicator (x ∈ real A))
    (nat_mem_omega i) (indicator_mem _),mem_real]

@[simp] theorem zeros_code (M : Set V) (A : Set ℕ) : zeros (code M (real A)) = A :=
  Set.ext fun i => by simp [zeros,code_at]

def test (M : Set V) (W : Mixed.Family) :=
  build M R N (fun x => indicator (zeros x ∈ W))

theorem test_mem (h : TransitiveZF M) (m : family W ∈ M) : test M W ∈ dom M F := by
  apply build_arrow h _ (fun _ _ => indicator_mem _)
  apply indicator_term h
  exact ((zeros_term h (first M 0)).mem (Term.param m)).congr fun _ _ => mem_family

theorem test_at (hx : x ∈ dom M R) (W : Mixed.Family) :
    val (test M W) x = indicator (zeros x ∈ W) :=
  build_apply (F := fun x => indicator (zeros x ∈ W)) hx (indicator_mem _)

def read (M : Set V) (u : V) : Mixed.Family :=
  {A | A ∈ reals M ∧ val u (code M (real A)) = nat 0}

theorem read_mem (h : TransitiveZF M) (hu : u ∈ dom M F) : family (read M u) ∈ M := by
  let P (a : V) := val u (code M a) = nat 0
  have d : Definable M (fun v : Env 1 => P (v 0)) :=
    (val_term h (Term.param ((arrow_iff.mp hu).1.1)) (code_term h (first M 0))).eq
      (Term.param (nat_mem_model h 0))
  have m := ((Term.param (n := 0) (reals_mem h)).comprehend h (fun _ => P) d).closed
    Fin.elim0 (fun i => Fin.elim0 i)
  suffices family (read M u) = ZFSet.sep P (family (reals M)) from this.symm ▸ m
  ext a
  rw [mem_family_iff,ZFSet.mem_sep,mem_family_iff]
  exact ⟨fun ⟨A,⟨hA,b⟩,e⟩ => ⟨⟨A,hA,e⟩,e ▸ b⟩,by
    rintro ⟨⟨A,hA,rfl⟩,b⟩
    exact ⟨A,⟨hA,b⟩,rfl⟩⟩

theorem read_test (h : TransitiveZF M) (a : W ⊆ reals M) : read M (test M W) = W := by
  ext A
  constructor
  · rintro ⟨b,c⟩
    simpa only [test_at (code_mem h b),zeros_code,indicator_zero] using c
  · intro b
    exact ⟨a b,by simp only [test_at (code_mem h (a b)),zeros_code,indicator_zero,b]⟩

open CoreSearch

theorem eval_add (h : TransitiveZF M) (r : Valid M ρ) (i j : Expr Γ N) :
    eval M (CoreSearch.add i j) ρ = nat (num (eval M i ρ) + num (eval M j ρ)) := by
  rw [CoreSearch.add,eval]
  generalize num (eval M j ρ) = n
  induction n with
  | zero => exact (nat_num (typed h r i)).symm
  | succ n ih =>
    have a : nat n ∈ dom M N := nat_mem_omega _
    have b : nat (num (eval M i ρ) + n) ∈ dom M N := nat_mem_omega _
    rw [run,ih,inc,beta h r _ a,beta h (r.push a) _ b]
    simp only [eval,push,num_nat,Nat.add_succ]

theorem eval_flip (h : TransitiveZF M) (r : Valid M ρ) (i : Expr Γ N) :
    eval M (CoreSearch.flip i) ρ = indicator (eval M i ρ ≠ nat 0) := by
  rw [CoreSearch.flip,eval]
  obtain ⟨n,e⟩ := mem_omega.mp (typed h r i)
  rw [← e,num_nat]
  have a (n : ℕ) : run (eval M Search.one ρ) (eval M stop ρ) n ∈ dom M N := by
    induction n with
    | zero => exact typed h r _
    | succ n ih => exact (eval_at (eval_at (typed h r stop) (nat_mem_omega n)).1 ih).1
  cases n with
  | zero => simp [run,Search.one,eval,indicator,num_nat]
  | succ n =>
    have b : nat n ∈ dom M N := nat_mem_omega _
    have t := a n
    unfold stop at *
    rw [run,beta h r _ b,beta h (r.push b) _ t]
    simp [eval,indicator,nat_inj.eq_iff]

theorem opposite_at (h : TransitiveZF M) (r : Valid M ρ) (t : Expr Γ R) (n : ℕ) :
    val (eval M (opposite t) ρ) (nat n) = indicator (val (eval M t ρ) (nat n) ≠ nat 0) := by
  have a : nat n ∈ dom M N := nat_mem_omega _
  rw [opposite,beta h r _ a,eval_flip h (r.push a),eval,eval_wk]
  rfl

theorem zeros_opposite (h : TransitiveZF M) (r : Valid M ρ) (t : Expr Γ R) :
    zeros (eval M (opposite t) ρ) = (zeros (eval M t ρ))ᶜ :=
  Set.ext fun i => by simp [zeros,opposite_at h r]

theorem eval_double (h : TransitiveZF M) (r : Valid M ρ) (t : Expr Γ R) :
    eval M (opposite (opposite t)) ρ = code M (real (zeros (eval M t ρ))) := by
  apply arrow_ext (typed h r _) (code_mem h (zeros_real h (typed h r t)))
  intro x hx
  obtain ⟨n,rfl⟩ := mem_omega.mp hx
  simp only [opposite_at h r,code_at,ne_eq,indicator_zero,not_not,zeros,Set.mem_ofPred_eq]

theorem zeros_meet (h : TransitiveZF M) (r : Valid M ρ) (t s : Expr Γ R) :
    zeros (eval M (meet t s) ρ) = zeros (eval M t ρ) ∩ zeros (eval M s ρ) := by
  ext n
  have a : nat n ∈ dom M N := nat_mem_omega _
  have b (u : Expr Γ R) : num (val (eval M u ρ) (nat n)) = 0 ↔
      val (eval M u ρ) (nat n) = nat 0 := by
    rw [← nat_inj.eq_iff,nat_num (eval_at (typed h r u) a).1]
  have f (u : Expr Γ R) : eval M (u.wk.app (.var .zero)) (push ρ N (nat n)) =
      val (eval M u ρ) (nat n) := by rw [eval,eval_wk]; rfl
  simp only [zeros,Set.mem_ofPred_eq,Set.mem_inter_iff,meet,beta h r _ a,
    eval_add h (r.push a),f,nat_inj.eq_iff,Nat.add_eq_zero_iff]
  exact and_congr (b t) (b s)

end

end Idempotent_Ultrafilters.Universe.FullType
