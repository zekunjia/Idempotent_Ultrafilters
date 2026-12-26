module

public import Idempotent_Ultrafilters.UniverseTrackLift
public import Idempotent_Ultrafilters.UniverseLayers

/-! # Well-founded evaluation on an internal graph of numerical nodes -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.InternalFold

open ForcingName Set

open scoped Classical

variable {N : Set V}

/-- The step can inspect the previous values only on the indicated
predecessors. No well-ordering or ordinal ranks have to be supplied. -/
structure Rules (N : Set V) where
  needs : ℕ → ℕ → Prop
  step : ℕ → V → V
  edge : ∀ {k} {i j : Env k → ℕ}, Number N i → Number N j →
    Definable N fun v => needs (i v) (j v)
  operation : ∀ {k} {i : Env k → ℕ} {x : Env k → V}, Number N i → Term N x →
    Term N fun v => step (i v) (x v)
  restrict : ∀ i, ∀ x ∈ N, ∀ y ∈ N, (∀ j, needs j i → readAt x j = readAt y j) →
    step i x = step i y
  founded : WellFounded needs

namespace Rules

variable (r : Rules N)

def Valid (P x : V) :=
  ∀ i : ℕ, nat i ∈ P → (∀ j, r.needs j i → nat j ∈ P) ∧ readAt x i = r.step i x

def Known (i : ℕ) := ∃ P ∈ N, ∃ x ∈ N, r.Valid P x ∧ nat i ∈ P

theorem valid_def (h : TransitiveZF N) {n} {p x : Env n → V}
    (hp : Term N p) (hx : Term N x) : Definable N fun v => r.Valid (p v) (x v) := by
  unfold Valid
  apply allNat h
  have i := (first N n).num h
  apply (Term.mem i hp.weaken).imp
  refine Definable.and ?_ ((hx.weaken.readAt i h).eq (r.operation i hx.weaken))
  apply allNat h
  have j := (first N (n+1)).num h
  exact (r.edge j i.lift).imp (Term.mem j hp.weaken.weaken)

theorem known_def (h : TransitiveZF N) {n} {i : Env n → ℕ} (hi : Number N i) :
    Definable N fun v => r.Known (i v) := by
  unfold Known
  apply Hierarchy.exValue
  apply Hierarchy.exValue
  have p := (first N n).weaken
  exact (r.valid_def h p (first N (n+1))).and (Term.mem hi.lift.lift p)

theorem agree {P Q x y : V} (mx : x ∈ N) (my : y ∈ N)
    (a : r.Valid P x) (b : r.Valid Q y) (i : ℕ) (ip : nat i ∈ P) (iq : nat i ∈ Q) :
    readAt x i = readAt y i := by
  induction i using r.founded.induction with
  | h i ih =>
    rw [(a i ip).2,(b i iq).2]
    exact r.restrict i x mx y my fun j e => ih j e ((a i ip).1 j e) ((b i iq).1 j e)

noncomputable def previous (i : ℕ) :=
  if e : r.Known i then readAt e.choose_spec.2.choose i else ∅

theorem prior {P x : V} (mp : P ∈ N) (mx : x ∈ N) (a : r.Valid P x)
    (i : ℕ) (ip : nat i ∈ P) : r.previous i = readAt x i := by
  have e : r.Known i := ⟨P,mp,x,mx,a,ip⟩
  rw [previous,dite_eq_left e]
  have t := e.choose_spec.2.choose_spec
  exact r.agree t.1 mx t.2.1 a i t.2.2 ip

end Rules

end Idempotent_Ultrafilters.Universe.InternalFold
