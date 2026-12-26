module

public import Idempotent_Ultrafilters.Parameters

/-!
# Coding a finite parameter tuple by one set

The input coordinate stays free throughout. Each step replaces two
parameters by their ordered pair and decodes it by two existential
quantifiers. The decoding formula itself has no parameters.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M S : Set V} {n : ℕ}

namespace ParameterPack

theorem formula (φ : Formula n) : Named M ∅ (fun v => φ.sat M v) := by
  refine ⟨0,Fin.elim0,fun i => Fin.elim0 i,φ,fun v _ => ?_⟩
  have e : Fin.append v (Fin.elim0 : Env 0) = v := by
    funext i
    exact Fin.append_left v Fin.elim0 i
  rw [e]

theorem parameterFree {P : Env n → Prop} (hp : Named M ∅ P) :
    ∃ φ : Formula n, ∀ v, (∀ i, v i ∈ M) → (P v ↔ φ.sat M v) := by
  obtain ⟨k,a,ha,φ,he⟩ := hp
  cases k with
  | zero =>
    refine ⟨φ,fun v hv => ?_⟩
    have e : Fin.append v a = v := funext (Fin.append_left v a)
    exact (he v hv).trans (by rw [e])
  | succ k => exact ((ha 0).2 : False).elim

private theorem fold (h : TransitiveZF M) (φ : Formula (n+3)) :
    ∃ ψ : Formula (n+2), ∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ M, ∀ a : Env n, (∀ i, a i ∈ M) →
      (φ.sat M (Fin.cons x (Fin.cons y (Fin.cons z a))) ↔
       ψ.sat M (Fin.cons x (Fin.cons (ZFSet.pair y z) a))) := by
  let P (v : Env (n+2)) :=
    ∃ y ∈ M, ∃ z ∈ M, v 1 = ZFSet.pair y z ∧
      φ.sat M (Fin.cons (v 0) (Fin.cons y (Fin.cons z (drop (drop v)))))
  have hp : Named M ∅ P := by
    unfold P
    apply Named.someValue
    apply Named.someValue
    let y := Expr.var M ∅ (1 : Fin (n+4))
    let z := Expr.var M ∅ (0 : Fin (n+4))
    refine ((Expr.var M ∅ (3 : Fin (n+4))).eq (y.pair z h)).and ?_
    let u : Fin (n+3) → Fin (n+4) := Fin.cons 2 (Fin.cons 1
      (Fin.cons 0 (fun i : Fin n => i.succ.succ.succ.succ)))
    apply ((formula φ).reindex u).congr
    intro v _
    have e : v ∘ u = Fin.cons (drop (drop v) 0) (Fin.cons (drop v 0)
        (Fin.cons (v 0) (drop (drop (drop (drop v)))))) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i => simp [u,drop]
    rw [e]
  obtain ⟨ψ,hψ⟩ := parameterFree hp
  refine ⟨ψ,fun x hx y hy z hz a ha => ?_⟩
  have e : ZFSet.pair y z ∈ M := (Term.param (n := 0) hy |>.pair (Term.param hz) h).closed
    Fin.elim0 (fun i => Fin.elim0 i)
  rw [← hψ _ (Definable.cons_mem hx (Definable.cons_mem e ha))]
  simp only [P,Fin.cons_one,Fin.cons_zero,drop_cons,ZFSet.pair_inj]
  constructor
  · exact fun he => ⟨_,hy,_,hz,⟨rfl,rfl⟩,he⟩
  · rintro ⟨_,_,_,_,⟨rfl,rfl⟩,he⟩
    exact he

theorem compress (h : TransitiveZF M) (seed : ∅ ∈ S)
    (pair : ∀ x ∈ M ∩ S, ∀ y ∈ M ∩ S, ZFSet.pair x y ∈ S)
    (a : Env n) (ha : ∀ i, a i ∈ M ∩ S) (φ : Formula (n+1)) :
    ∃ p ∈ M ∩ S, ∃ ψ : Formula 2, ∀ x ∈ M,
      φ.sat M (Fin.cons x a) ↔ ψ.sat M (Fin.cons x (fun _ : Fin 1 => p)) := by
  induction n with
  | zero =>
    refine ⟨∅,⟨h.empty,seed⟩,subst φ (fun _ => 0),fun x _ => ?_⟩
    rw [sat_subst]
    have eq : Fin.cons x a = (Fin.cons x (fun _ : Fin 1 => (∅ : V))) ∘
        (fun _ : Fin 1 => (0 : Fin 2)) := by
      funext i
      rw [show i = 0 from Fin.ext (by omega)]
      rfl
    exact iff_of_eq (congrArg (φ.sat M) eq)
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨a 0,ha 0,φ,fun x _ => ?_⟩
      have eq : a = (fun _ : Fin 1 => a 0) := funext fun i => congrArg a (Fin.ext (by omega))
      exact iff_of_eq (congrArg (fun b => φ.sat M (Fin.cons x b)) eq)
    | succ n =>
      have hm : ZFSet.pair (a 0) (a 1) ∈ M :=
        ((Term.param (n := 0) (ha 0).1).pair (Term.param (ha 1).1) h).closed
          Fin.elim0 (fun i => Fin.elim0 i)
      have ht : ∀ i, drop (drop a) i ∈ M ∩ S := fun i => ha i.succ.succ
      obtain ⟨ψ,hψ⟩ := fold h φ
      let b : Env (n+1) := Fin.cons (ZFSet.pair (a 0) (a 1)) (drop (drop a))
      have hb : ∀ i, b i ∈ M ∩ S :=
        Definable.cons_mem ⟨hm,pair _ (ha 0) _ (ha 1)⟩ ht
      obtain ⟨p,hp,θ,hθ⟩ := ih b hb ψ
      refine ⟨p,hp,θ,fun x hx => ?_⟩
      have e : Fin.cons (a 0) (Fin.cons (a 1) (drop (drop a))) = a := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => cases i using Fin.cases <;> simp [drop]
      have he := hψ x hx _ (ha 0).1 _ (ha 1).1 _ (fun i => (ht i).1)
      rw [e] at he
      exact he.trans (hθ x hx)

end ParameterPack

theorem pack_named (h : TransitiveZF M) {S : Set V} (seed : ∅ ∈ S)
    (pair : ∀ x ∈ M ∩ S, ∀ y ∈ M ∩ S, ZFSet.pair x y ∈ S)
    {P : Env 1 → Prop} (hp : Named M S P) :
    ∃ a ∈ M ∩ S, ∃ φ : Formula 2, ∀ x ∈ M,
      P (fun _ => x) ↔ φ.sat M (Fin.cons x (fun _ : Fin 1 => a)) := by
  obtain ⟨k,a,ha,φ,hφ⟩ := hp
  let u : Fin (1+k) → Fin (k+1) := Fin.append (fun _ : Fin 1 => 0) Fin.succ
  obtain ⟨p,hp',ψ,hψ⟩ := ParameterPack.compress h seed pair a ha (subst φ u)
  refine ⟨p,hp',ψ,fun x hx => ?_⟩
  have eq : Fin.cons x a ∘ u = Fin.append (fun _ : Fin 1 => x) a := by
    funext i
    cases i using Fin.addCases <;> simp [u]
  have he := hψ x hx
  rw [sat_subst,eq] at he
  exact (hφ _ (fun _ => hx)).trans he

end Idempotent_Ultrafilters.Universe
