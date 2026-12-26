module

public import Idempotent_Ultrafilters.UniverseProduct

/-! # Internal extensions of filters by a family of generators -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {F U : Mixed.Family} {k : ℕ}

def joinBase (S F U : Mixed.Family) (T : Set ℕ → Set ℕ) : Mixed.Family :=
  {X ∈ S | ∃ B ∈ F, ∃ A ∈ U, B ∩ T A ⊆ X}

theorem subsetReal (h : TransitiveZF M) {x y : Env k → Set ℕ}
    (hx : RealTerm M x) (hy : RealTerm M y) :
    Definable M (fun v => x v ⊆ y v) := by
  have e := (first M k).num h
  apply (allNat h (fun v n => n ∈ x v → n ∈ y v)
    ((FilterTest.digit e hx.weaken).imp (FilterTest.digit e hy.weaken))).congr
  exact fun _ _ => ⟨fun p _ => p _,fun p _ he => p he⟩

theorem interReal (h : TransitiveZF M) {x y : Env k → Set ℕ}
    (hx : RealTerm M x) (hy : RealTerm M y) :
    RealTerm M (fun v => x v ∩ y v) := by
  have e := (first M k).num h
  exact realAbstraction h (fun v n => n ∈ x v ∧ n ∈ y v)
    ((FilterTest.digit e hx.weaken).and (FilterTest.digit e hy.weaken))

theorem join_mem (h : TransitiveZF M) (hf : family F ∈ M) (hu : family U ∈ M)
    (T : Set ℕ → Set ℕ) (ht : ∀ {a : Env 3 → Set ℕ}, RealTerm M a →
      RealTerm M (fun v => T (a v))) :
    family (joinBase (reals M) F U T) ∈ M := by
  apply byRule h (fun X => ∃ B ∈ F, ∃ A ∈ U, B ∩ T A ⊆ X)
  have g : Definable M fun v : Env 1 =>
      ∃ B ∈ reals M, B ∈ F ∧ ∃ A ∈ reals M, A ∈ U ∧ B ∩ T A ⊆ asReal (v 0) := by
    apply exReal h
    have b := (first M 1).toReal h
    apply ((b.mem (Term.param hf)).congr fun _ _ => mem_family).and
    apply exReal h
    have a := (first M 2).toReal h
    apply ((a.mem (Term.param hu)).congr fun _ _ => mem_family).and
    exact subsetReal h (interReal h b.weaken (ht a)) ((first M 0).toReal h).weaken.weaken
  apply g.congr
  intro v _
  exact ⟨fun ⟨B,_,hb,A,_,ha,he⟩ => ⟨B,hb,A,ha,he⟩,
    fun ⟨B,hb,A,ha,he⟩ => ⟨B,domain h hf hb,hb,A,domain h hu ha,ha,he⟩⟩

end Idempotent_Ultrafilters.Universe
