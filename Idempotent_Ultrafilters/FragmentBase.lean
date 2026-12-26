module

public import Mathlib.Order.Filter.Basic
public import Idempotent_Ultrafilters.UniverseLift

/-! # Finite first-order tests on transitive domains -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fragment

open ForcingName Set Filter

variable {M N : Set V}

/-- A transitive domain need not satisfy either of the two schemes. -/
def Down (M : Set V) := ∀ ⦃x y : V⦄, x ∈ M → y ∈ x → y ∈ M

def Valid (φ : Formula 0) := ∀ M : Set V, TransitiveZF M → φ.sat M Fin.elim0

/-- A large set of domains contains all transitive models of some
single first-order sentence valid in every transitive ZF model. -/
def fragments : Filter (Set V) where
  sets := {A | ∃ φ : Formula 0, Valid φ ∧
    ∀ M : Set V, Down M → φ.sat M Fin.elim0 → M ∈ A}
  univ_sets := by
    refine ⟨.neg (.ex (.neg (.eq 0 0))),?_,fun _ _ _ => trivial⟩
    simp [Valid,Formula.sat]
  sets_of_superset := by
    rintro A B ⟨φ,v,h⟩ ab
    exact ⟨φ,v,fun M t e => ab (h M t e)⟩
  inter_sets := by
    rintro A B ⟨φ,v,h⟩ ⟨ψ,w,k⟩
    exact ⟨φ.and ψ,fun M t => ⟨v M t,w M t⟩,
      fun M t e => ⟨h M t e.1,k M t e.2⟩⟩

theorem down : ∀ᶠ M in fragments, Down M := by
  obtain ⟨φ,v,_⟩ := fragments.univ_sets
  exact ⟨φ,v,fun _ h _ => h⟩

theorem at_zf {P : Set V → Prop} (s : ∀ᶠ M in fragments, P M)
    (h : TransitiveZF M) : P M := by
  obtain ⟨_,v,p⟩ := s
  exact p M (fun _ _ => h.transitive) (v M h)

variable {n k : ℕ}

/-- Parameter-free, uniform on the models of a finite fragment. -/
def Test (P : Set V → Env n → Prop) :=
  ∃ φ : Formula n, ∀ᶠ M in fragments, ∀ v, (∀ i, v i ∈ M) → (P M v ↔ φ.sat M v)

namespace Test

variable {P Q : Set V → Env n → Prop}

theorem congr' (a : Test P)
    (eq : ∀ᶠ M in fragments, ∀ v, (∀ i, v i ∈ M) → (P M v ↔ Q M v)) : Test Q := by
  obtain ⟨φ,h⟩ := a
  refine ⟨φ,?_⟩
  filter_upwards [h,eq] with M h e v hv using (e v hv).symm.trans (h v hv)

theorem congr (a : Test P)
    (eq : ∀ M v, (∀ i, v i ∈ M) → (P M v ↔ Q M v)) : Test Q :=
  a.congr' (Eventually.of_forall eq)

theorem neg (a : Test P) : Test fun M v => ¬ P M v := by
  obtain ⟨φ,h⟩ := a
  exact ⟨φ.neg,h.mono fun _ he v hv => not_congr (he v hv)⟩

theorem and (a : Test P) (b : Test Q) : Test fun M v => P M v ∧ Q M v := by
  obtain ⟨φ,h⟩ := a
  obtain ⟨ψ,g⟩ := b
  exact ⟨φ.and ψ,(h.and g).mono fun _ t v hv => and_congr (t.1 v hv) (t.2 v hv)⟩

theorem or (a : Test P) (b : Test Q) : Test fun M v => P M v ∨ Q M v :=
  (a.neg.and b.neg).neg.congr fun _ _ _ => by tauto

theorem imp (a : Test P) (b : Test Q) : Test fun M v => P M v → Q M v :=
  (a.and b.neg).neg.congr fun _ _ _ => by tauto

theorem iff (a : Test P) (b : Test Q) : Test fun M v => P M v ↔ Q M v :=
  ((a.imp b).and (b.imp a)).congr fun _ _ _ => by tauto

theorem reindex (a : Test P) (u : Fin n → Fin k) : Test fun M (v : Env k) => P M (v ∘ u) := by
  obtain ⟨φ,h⟩ := a
  exact ⟨subst φ u,h.mono fun _ he v hv =>
    (he _ (fun i => hv (u i))).trans (sat_subst φ u v).symm⟩

end Test

theorem exValue (P : Set V → Env n → V → Prop)
    (a : Test fun M (v : Env (n+1)) => P M (drop v) (v 0)) :
    Test fun M v => ∃ x ∈ M, P M v x := by
  obtain ⟨φ,h⟩ := a
  refine ⟨φ.ex,h.mono fun M he v hv => ?_⟩
  apply exists_congr
  intro x
  exact and_congr_right fun hx =>
    by simpa only [drop_cons,Fin.cons_zero] using he _ (Definable.cons_mem hx hv)

theorem allValue (P : Set V → Env n → V → Prop)
    (a : Test fun M (v : Env (n+1)) => P M (drop v) (v 0)) :
    Test fun M v => ∀ x ∈ M, P M v x :=
  (exValue (fun M v x => ¬ P M v x) a.neg).neg.congr fun _ _ _ => by simp

theorem Test.transfer {P : Set V → Env n → Prop} (t : Test P)
    (a : ∀ M, TransitiveZF M → ∀ v, (∀ i, v i ∈ M) → P M v) :
    ∀ᶠ M in fragments, ∀ v, (∀ i, v i ∈ M) → P M v := by
  induction n with
  | zero =>
    obtain ⟨φ,h⟩ := t
    have val : Valid φ := fun M m => (at_zf h m _ (fun i => Fin.elim0 i)).mp
      (a M m _ (fun i => Fin.elim0 i))
    have ev : ∀ᶠ M in fragments, φ.sat M Fin.elim0 := ⟨φ,val,fun _ _ => id⟩
    filter_upwards [h,ev] with M he e v hv
    exact (he v hv).mpr (Subsingleton.elim (Fin.elim0 : Env 0) v ▸ e)
  | succ n ih =>
    have u := allValue (fun M (v : Env n) x => P M (Fin.cons x v)) (by
      apply t.congr
      intro M v _
      rw [show Fin.cons (v 0) (drop v) = v by funext i; cases i using Fin.cases <;> rfl])
    filter_upwards [ih u (fun M m _ hv x hx => a M m _ (Definable.cons_mem hx hv))] with M he v hv
    simpa only [show Fin.cons (v 0) (drop v) = v by funext i; cases i using Fin.cases <;> rfl]
      using he (drop v) (fun i => hv i.succ) (v 0) (hv 0)

end Idempotent_Ultrafilters.Universe.Fragment
