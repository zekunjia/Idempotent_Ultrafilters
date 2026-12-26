module

public import Idempotent_Ultrafilters.FcProgramAxioms
public import Idempotent_Ultrafilters.FcProgramAlphabet
public import Idempotent_Ultrafilters.FcElementaryTests

/-! # Program induction in elementary combinator chains

Each numerical test uses finitely many internal parameters. Place these
in a single assignment before using the quantifier-free induction rule.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Programs

open Henkin
open PRCode (Vocabulary)
open scoped Classical
variable {C : Chain .elementary} {V : Vocabulary} {Γ : Ctx}

private def Supports (e : Assignment C.tower Γ) (s : Finset C.Num) : Prop :=
  ∀ y ∈ s, ∃ t : Term Γ N, C.val e t = y

private theorem Supports.mono {e : Assignment C.tower Γ} {s t : Finset C.Num}
    (a : Supports (C := C) e s) (b : t ⊆ s) : Supports (C := C) e t := fun y d => a y (b d)

private theorem supports (s : Finset C.Num) :
    ∃ Γ, ∃ e : Assignment C.tower Γ, Supports (C := C) e s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],C.emptyAssignment,by simp [Supports]⟩
  | @insert y s _ ih =>
    obtain ⟨Γ,e,a⟩ := ih
    obtain ⟨x,rfl⟩ := embed_surjective C N y
    refine ⟨N::Γ,Assignment.cons x e,?_⟩
    intro y d
    rcases Finset.mem_insert.mp d with rfl|d
    · exact ⟨.var .here,rfl⟩
    obtain ⟨t,ht⟩ := a y d
    exact ⟨t.wk,(Chain.val_wk (C := C) (e := e) t x).trans ht⟩

variable {U : Ops C.Num} (d : Valid V ((ops C).rewire U))

private theorem computed {f : C.Num → C.Num} (a : d.model.Computed f) :
    ∃ s : Finset C.Num, ∀ {Γ : Ctx} (e : Assignment C.tower Γ),
      Supports (C := C) e s → ∃ t : Term (N::Γ) N, ∀ i : Thread C.tower N,
        C.val (Assignment.cons i e) t = f (embed C i) := by
  induction a with
  | id => exact ⟨∅,fun _ _ => ⟨.var .here,fun _ => rfl⟩⟩
  | const y =>
    refine ⟨{y},?_⟩
    intro Γ e c
    obtain ⟨t,a⟩ := c y (Finset.mem_singleton_self _)
    exact ⟨t.wk,fun i => (Chain.val_wk (C := C) (e := e) t i).trans a⟩
  | @apply n p f _ ih =>
    choose s hs using ih
    refine ⟨Finset.univ.biUnion s,?_⟩
    intro Γ e c
    choose t ht using fun j => hs j e (c.mono
      (show s j ⊆ Finset.univ.biUnion s from fun _ hx =>
        Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx⟩))
    refine ⟨run p t,fun i => ?_⟩
    rw [val_run]
    exact congrArg ((ops C).app p) (funext fun j => ht j i)

private theorem matrix {P : C.Num → Prop} (a : d.model.Test P) :
    ∃ s : Finset C.Num, ∀ {Γ : Ctx} (e : Assignment C.tower Γ),
      Supports (C := C) e s → ∃ p : Form (N::Γ), QF p ∧ ∀ i : Thread C.tower N,
        C.Holds (Assignment.cons i e) p ↔ P (embed C i) := by
  induction a with
  | eq a b =>
    obtain ⟨s,f⟩ := computed d a
    obtain ⟨t,g⟩ := computed d b
    refine ⟨s ∪ t,?_⟩
    intro Γ e c
    obtain ⟨x,hx⟩ := f e (c.mono Finset.subset_union_left)
    obtain ⟨y,hy⟩ := g e (c.mono Finset.subset_union_right)
    exact ⟨.eq x y,.eq _ _,fun i => by rw [Chain.holds_eq,hx,hy]⟩
  | bot =>
    exact ⟨∅,fun _ _ => ⟨.bot,.bot,fun _ => iff_of_false Chain.holds_bot id⟩⟩
  | imp _ _ ih jh =>
    obtain ⟨s,f⟩ := ih
    obtain ⟨t,g⟩ := jh
    refine ⟨s ∪ t,?_⟩
    intro Γ e c
    obtain ⟨x,hx,tx⟩ := f e (c.mono Finset.subset_union_left)
    obtain ⟨y,hy,ty⟩ := g e (c.mono Finset.subset_union_right)
    exact ⟨.imp x y,.imp hx hy,fun i => by rw [Chain.holds_imp,tx,ty]⟩
  | and _ _ ih jh =>
    obtain ⟨s,f⟩ := ih
    obtain ⟨t,g⟩ := jh
    refine ⟨s ∪ t,?_⟩
    intro Γ e c
    obtain ⟨x,hx,tx⟩ := f e (c.mono Finset.subset_union_left)
    obtain ⟨y,hy,ty⟩ := g e (c.mono Finset.subset_union_right)
    exact ⟨.and x y,.and hx hy,fun i => by rw [Chain.holds_and,tx,ty]⟩

private theorem matrix_induct (e : Assignment C.tower Γ) {p : Form (N::Γ)} (hp : QF p)
    {P : C.Num → Prop} (a : ∀ i : Thread C.tower N,
      C.Holds (Assignment.cons i e) p ↔ P (embed C i))
    (z : P C.zero) (s : ∀ i, P i → P (C.succ i)) : ∀ i, P i := by
  let q : Form Γ := .all N (.imp p (p.subst advance))
  have b : BasicProof [] (.imp (p.inst (.num 0)) (.imp q (.all N p))) := by
    apply Proof.intro
    apply Proof.intro
    apply Proof.induction p (.inr (.matrix hp)) first.add
    have step : BasicProof (up [q,p.inst (.num 0)] N) (.imp p (p.subst advance)) :=
      Proof.atNew first
    exact .mp step.add first
  have base : C.Holds e (p.inst (.num 0)) := by
    rw [Chain.holds_inst,a]
    exact z
  have step : C.Holds e q := by
    apply Chain.holds_all.mpr
    intro i
    rw [Chain.holds_imp,a,Chain.holds_subst]
    let v : Assignment C.tower (N::Γ) := Assignment.cons i e
    let j := v.eval (Term.succ (.var .here))
    have r : Eq (α := Assignment C.tower (N::Γ)) (v.pull advance) (Assignment.cons j e) := by
      funext _ w
      cases w <;> rfl
    change P (embed C i) → C.Holds (v.pull advance) p
    rw [r,a]
    exact s _
  have b' := Chain.holds_imp.mp (Chain.holds_imp.mp (Chain.proof b (by simp)) base) step
  intro x
  obtain ⟨i,rfl⟩ := embed_surjective C N x
  exact (a i).mp (Chain.holds_all.mp b' i)

theorem arithmetic_rewire : d.model.Arithmetic where
  nonzero := C.succ_ne_zero
  injective := C.succ_injective
  induct a := by
    obtain ⟨s,hs⟩ := matrix d a
    obtain ⟨Γ,e,c⟩ := supports s
    obtain ⟨p,hp,b⟩ := hs e c
    exact matrix_induct e hp b

theorem Valid.arithmetic (d : Valid V (ops C)) : d.model.Arithmetic :=
  arithmetic_rewire (U := ops C) d

end Idempotent_Ultrafilters.Higher.Fc.Programs
