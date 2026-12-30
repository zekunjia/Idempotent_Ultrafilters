module

public import Idempotent_Ultrafilters.FullTypeSubstitution
public import Idempotent_Ultrafilters.LambdaProof

/-! # Numerical choice and soundness in the internal hierarchy -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.FullType

open ForcingName Higher.Lambda
open scoped Classical

noncomputable section

variable {M : Set V} {k : ℕ} {Γ Δ : Ctx} {σ τ : Ty}


variable {ρ : Values Γ}

theorem least_term (h : TransitiveZF M) (P : V → ℕ → Prop) [∀ x, DecidablePred (P x)]
    (d : ∀ {k : ℕ} {x : Env k → V} {i : Env k → ℕ}, Term M x → Number M i →
      Definable M (fun v => P (x v) (i v))) (e : ∀ x, ∃ i, P x i) :
    Term M (fun v : Env 1 => nat (Nat.find (e (v 0)))) := by
  apply Term.of_graph (fun _ _ => nat_mem_model h _)
  let Q (v : Env 2) (i : ℕ) := v 0 = nat i ∧ P (drop v 0) i ∧ ∀ j, j < i → ¬ P (drop v 0) j
  have g : Definable M (fun v : Env 2 => ∃ i, Q v i) := by
    apply exNat h Q
    have i := (first M 2).num h
    have x := (first M 0).weaken.weaken
    apply ((first M 1).weaken.eq i).and
    apply (d x i).and
    apply allNat h
    have j := (first M 3).num h
    exact ((j.mem i.lift).congr (fun _ _ => nat_mem)).imp (d x.weaken j).neg
  refine g.congr fun v _ => ⟨?_,?_⟩
  · rintro ⟨i,hi,pi,m⟩
    have a := Nat.find_min' (e (drop v 0)) pi
    have b := le_of_not_gt fun t => m _ t (Nat.find_spec (e (drop v 0)))
    exact hi.trans (congrArg nat (le_antisymm b a))
  · intro hi
    exact ⟨_,hi,Nat.find_spec _,fun _ t => Nat.find_min _ t⟩

theorem sat_choice (h : TransitiveZF M) (r : Valid M ρ) (p : Form (N::σ::Γ)) :
    sat M (choice σ p) ρ := by
  let P (x : V) (i : ℕ) := x ∈ dom M σ → sat M p (push (push ρ σ x) N (nat i))
  intro a
  have ex (x : V) : ∃ i, P x i := by
    by_cases b : x ∈ dom M σ
    · obtain ⟨z,hz,t⟩ := a x b
      obtain ⟨i,rfl⟩ := mem_omega.mp hz
      exact ⟨i,fun _ => t⟩
    · exact ⟨0,fun e => (b e).elim⟩
  let f (x : V) := nat (Nat.find (ex x))
  have m (x) (_ : x ∈ dom M σ) : f x ∈ dom M N := nat_mem_omega _
  have tf : Term M (fun v : Env 1 => f (v 0)) := by
    apply least_term h P _ ex
    intro k x i hx hi
    apply (hx.mem (Term.param (dom_mem h σ))).imp
    apply sat_def h p (r := fun v => push (push ρ σ (x v)) N (nat (i v)))
    intro t l
    match l with
    | .zero => exact hi
    | .succ .zero => exact hx
    | .succ (.succ j) => exact r.params h _ j
  refine ⟨build M σ N f,build_arrow h tf m,fun x hx => ?_⟩
  apply (sat_substitution M p (Higher.Lambda.choose σ)
    (ρ := push (push ρ σ x) N (f x)) ?_).mpr (Nat.find_spec (ex x) hx)
  intro t l
  match l with
  | .zero => exact build_apply hx (m _ hx)
  | .succ .zero | .succ (.succ _) => rfl

def Satisfies (M : Set V) (ρ : Values Γ) (H : List (Form Γ)) := ∀ p ∈ H, sat M p ρ

theorem Satisfies.cons {H : List (Form Γ)} {p : Form Γ}
    (s : Satisfies M ρ H) (a : sat M p ρ) : Satisfies M ρ (p::H) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact a
  · exact s q hq

theorem Satisfies.lift {H : List (Form Γ)} (s : Satisfies M ρ H) (σ : Ty) (x : V) :
    Satisfies M (push ρ σ x) (up H σ) := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  exact (sat_wk _ _ _ _ _).mpr (s p hp)

theorem sound (h : TransitiveZF M) {H : List (Form Γ)} {p : Form Γ} {full : Bool}
    (d : Proof full H p .recursion) (r : Valid M ρ) (s : Satisfies M ρ H) :
    sat M p ρ := by
  generalize eqn : ArithmeticRules.recursion = rules at d
  induction d with
  | hyp hp => exact s _ hp
  | intro _ ih => exact fun a => ih r (s.cons a) eqn
  | mp _ _ ih jh => exact ih r s eqn (jh r s eqn)
  | classical _ ih => exact Classical.byContradiction fun a => ih r (s.cons a) eqn
  | conj _ _ ih jh => exact ⟨ih r s eqn,jh r s eqn⟩
  | left _ ih => exact (ih r s eqn).1
  | right _ ih => exact (ih r s eqn).2
  | gen _ ih => exact fun x hx => ih (r.push hx) (s.lift _ x) eqn
  | spec x _ ih => exact (sat_inst _ _ _ _).mpr (ih r s eqn _ (typed h r x))
  | witness x _ ih => exact ⟨_,typed h r x,(sat_inst _ _ _ _).mp (ih r s eqn)⟩
  | obtain _ _ ih jh =>
    obtain ⟨x,hx,a⟩ := ih r s eqn
    exact (sat_wk _ _ _ _ _).mp (jh (r.push hx) ((s.lift _ x).cons a) eqn)
  | refl => exact (sat_equal h r _ _).mpr rfl
  | replace p _ _ ih jh =>
    rw [sat_inst,← ((sat_equal h r _ _).mp (ih r s eqn))]
    exact (sat_inst _ _ _ _).mp (jh r s eqn)
  | defining he => subst_vars; exact (sat_equal h r _ _).mpr (equation h r he)
  | nonzero x => exact fun e => Nat.succ_ne_zero _ (nat_inj e)
  | injective x y =>
    intro e
    have a := Nat.succ.inj (nat_inj e)
    exact (nat_num (typed h r x)).symm.trans ((congrArg nat a).trans (nat_num (typed h r y)))
  | induction p _ _ _ ih jh =>
    intro z hz
    obtain ⟨n,rfl⟩ := mem_omega.mp hz
    clear hz
    induction n with
    | zero => exact (sat_inst _ p .zero _).mp (ih r s eqn)
    | succ n g =>
      have hn : nat n ∈ dom M N := nat_mem_omega _
      apply (sat_substitution M p advance (ρ := push ρ N (nat (n+1))) (η := push ρ N (nat n)) ?_).mp
        (jh (r.push hn) ((s.lift N _).cons g) eqn)
      intro t i
      cases i with
      | zero => simp only [advance,eval,push,num_nat]
      | succ => rfl
  | ac p _ _ => exact sat_choice h r p

end

end Idempotent_Ultrafilters.Universe.FullType
