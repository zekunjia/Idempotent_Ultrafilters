module

public import Idempotent_Ultrafilters.FullTypeZeros
public import Idempotent_Ultrafilters.PureSite

/-! # The finite-type freeness clauses express exactly internal free ultrafilters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.FullType

open ForcingName Higher.Lambda
open scoped Classical

noncomputable section

variable {M : Set V} {k : ℕ} {Γ Δ : Ctx} {σ τ : Ty}


open CoreSearch

variable {u : V} {W : Mixed.Family}

def Represents (M : Set V) (u : V) (W : Mixed.Family) :=
  ∀ x ∈ dom M R, val u x = nat 0 ↔ zeros x ∈ W

theorem represents_test (M : Set V) (W : Mixed.Family) : Represents M (test M W) W := by
  intro x hx
  rw [test_at hx,indicator_zero]

def input : Expr [R,F] R := .var .zero
def firstInput : Expr [R,R,F] R := .var (.succ .zero)
def secondInput : Expr [R,R,F] R := .var .zero

def oneEnv (u x : V) := push (push nil F u) R x
def twoEnv (u x y : V) := push (oneEnv u x) R y

theorem oneValid (hu : u ∈ dom M F) {x : V} (hx : x ∈ dom M R) :
    Valid M (oneEnv u x) := ((valid_nil M).push hu).push hx

theorem twoValid (hu : u ∈ dom M F) {x y : V} (hx : x ∈ dom M R) (hy : y ∈ dom M R) :
    Valid M (twoEnv u x y) := (oneValid hu hx).push hy

theorem sat_later (h : TransitiveZF M) {ρ : Values Γ} (r : Valid M ρ)
    (x : Expr Γ R) (n : ℕ) :
    sat M (later x.wk (.var .zero)) (push ρ N (nat n)) ↔
      ∃ j : ℕ, n+1+j ∈ zeros (eval M x ρ) := by
  have a : nat n ∈ dom M N := nat_mem_omega _
  have e (j : ℕ) :
      sat M (Search.isZero (x.wk.wk.app (CoreSearch.add
        (.succ (.var (.succ .zero))) (.var .zero)))) (push (push ρ N (nat n)) N (nat j)) ↔
        n+1+j ∈ zeros (eval M x ρ) := by
    have b : nat j ∈ dom M N := nat_mem_omega _
    rw [Search.isZero,sat,eval,eval_wk,eval_wk,eval_add h ((r.push a).push b)]
    simp only [eval,push,num_nat]
    rfl
  constructor
  · rintro ⟨y,hy,c⟩
    obtain ⟨j,rfl⟩ := mem_omega.mp hy
    exact ⟨j,(e j).mp c⟩
  · rintro ⟨j,b⟩
    exact ⟨_,nat_mem_omega j,(e j).mpr b⟩

def free : Form [F] := freeness .zero

theorem clauses (M : Set V) (u : V) :
    sat M free (push nil F u) ↔
      ((∀ x ∈ dom M R, val u x ≠ nat 0 →
          val u (eval M (opposite input) (oneEnv u x)) = nat 0) ∧
        (∀ x ∈ dom M R, val u x = nat 0 → ∀ i ∈ dom M N,
          sat M (later input.wk (.var .zero)) (push (oneEnv u x) N i))) ∧
      (∀ x ∈ dom M R, ∀ y ∈ dom M R,
        val u (eval M (meet firstInput secondInput) (twoEnv u x y)) = nat 0 → val u y = nat 0) ∧
      (∀ x ∈ dom M R, ∀ y ∈ dom M R, val u x = nat 0 → val u y = nat 0 →
        val u (eval M (meet firstInput secondInput) (twoEnv u x y)) = nat 0) ∧
      (∀ x ∈ dom M R,
        val u x = val u (eval M (opposite (opposite input)) (oneEnv u x))) :=
  Iff.rfl

theorem realizes_free (h : TransitiveZF M) (m : family W ∈ M) (a : Mixed.FreeOn (reals M) W) :
    sat M free (push nil F (test M W)) := by
  have t := test_mem h m
  have v := represents_test M W
  apply (clauses _ _).mpr
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro x hx nx
    have r := oneValid t hx
    apply (v _ (typed h r (opposite input))).mpr
    rw [zeros_opposite h r]
    exact (a.either _ (zeros_real h hx)).resolve_left (fun e => nx ((v _ hx).mpr e))
  · intro x hx bx i hi
    obtain ⟨n,rfl⟩ := mem_omega.mp hi
    apply (sat_later h (oneValid t hx) input n).mpr
    obtain ⟨k,hk,hk'⟩ := free_disjoint a ((v _ hx).mp bx) (Pure.tail h a n)
    refine ⟨k - (n+1),?_⟩
    rw [Nat.add_sub_of_le (show n+1 ≤ k from hk')]
    exact hk
  · intro x hx y hy e
    have r := twoValid t hx hy
    have b := (v _ (typed h r (meet firstInput secondInput))).mp e
    rw [zeros_meet h r] at b
    exact (v _ hy).mpr (a.upward b (zeros_real h hy) Set.inter_subset_right)
  · intro x hx y hy e d
    have r := twoValid t hx hy
    apply (v _ (typed h r (meet firstInput secondInput))).mpr
    rw [zeros_meet h r]
    exact a.inter ((v _ hx).mp e) ((v _ hy).mp d)
  · intro x hx
    have r := oneValid t hx
    rw [eval_double h r,test_at hx,test_at (code_mem h (zeros_real h (typed h r input))),
      zeros_code]
    rfl

theorem represents_read (h : TransitiveZF M) (hu : u ∈ dom M F)
    (a : sat M free (push nil F u)) : Represents M u (read M u) := by
  intro x hx
  have e := (clauses M u |>.mp a).2.2.2 x hx
  rw [eval_double h (oneValid hu hx)] at e
  exact ⟨fun d => ⟨zeros_real h hx,e.symm.trans d⟩,fun d => e.trans d.2⟩

theorem read_free (h : TransitiveZF M) (hu : u ∈ dom M F)
    (a : sat M free (push nil F u)) : Mixed.FreeOn (reals M) (read M u) := by
  have v := represents_read h hu a
  obtain ⟨⟨d,p⟩,b,c,_⟩ := (clauses _ _).mp a
  have progress (A) (e : A ∈ read M u) (n : ℕ) : ∃ j : ℕ, n+1+j ∈ A := by
    have t := code_mem h e.1
    have f := (sat_later h (oneValid hu t) input n).mp (p _ t e.2 _ (nat_mem_omega n))
    change ∃ j : ℕ, n+1+j ∈ zeros (code M (real A)) at f
    rwa [zeros_code] at f
  have empty : ∅ ∉ read M u := by
    intro e
    obtain ⟨_,k⟩ := progress _ e 0
    exact k
  have either (A) (hA : A ∈ reals M) : A ∈ read M u ∨ Aᶜ ∈ read M u := by
    have t := code_mem h hA
    have r := oneValid hu t
    refine or_iff_not_imp_left.mpr fun z => ?_
    have m := (v _ (typed h r (opposite input))).mp (d _ t (fun q => z ⟨hA,q⟩))
    rw [zeros_opposite h r] at m
    change (zeros (code M (real A)))ᶜ ∈ read M u at m
    rwa [zeros_code] at m
  refine ⟨fun _ e => e.1,?_,empty,?_,?_,either,?_⟩
  · simpa using (either ∅ (empty_real h)).resolve_left empty
  · intro A B e t sub
    have i := code_mem h e.1
    have j := code_mem h t
    have r := twoValid hu i j
    refine ⟨t,b _ i _ j ((v _ (typed h r (meet firstInput secondInput))).mpr ?_)⟩
    rw [zeros_meet h r]
    change zeros (code M (real A)) ∩ zeros (code M (real B)) ∈ read M u
    rwa [zeros_code,zeros_code,Set.inter_eq_self_of_subset_left sub]
  · intro A B e t
    have i := code_mem h e.1
    have j := code_mem h t.1
    have r := twoValid hu i j
    have m := (v _ (typed h r (meet firstInput secondInput))).mp (c _ i _ j e.2 t.2)
    rw [zeros_meet h r] at m
    change zeros (code M (real A)) ∩ zeros (code M (real B)) ∈ read M u at m
    rwa [zeros_code,zeros_code] at m
  · intro n e
    obtain ⟨j,hj⟩ := progress _ e n
    change n+1+j = n at hj
    omega

end

end Idempotent_Ultrafilters.Universe.FullType
