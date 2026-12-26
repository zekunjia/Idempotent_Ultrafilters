module

public import Idempotent_Ultrafilters.BasisStructure
public import Idempotent_Ultrafilters.UniverseSmall
public import Idempotent_Ultrafilters.UniverseEnum
public import Idempotent_Ultrafilters.UniverseTrackDiagonal

/-! # Duplicate-free enumeration of an internally countable domain -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.BasisStructure

open ForcingName

variable {M : Set V} {D : V}

/-- Keep only the first occurrence of each valid value of the original
partial graph. The set of retained indices is an infinite internal real,
so its increasing enumeration gives a bijection without a choice axiom. -/
theorem enumerate_small (h : TransitiveZF M) (md : D ∈ M) (sd : SmallSet M D)
    (inf : {x | x ∈ D}.Infinite) :
    ∃ e : ℕ → V, omegaGraph e ∈ M ∧ Function.Injective e ∧ Set.range e = {x | x ∈ D} := by
  classical
  obtain ⟨g,mg,fg,cover⟩ := sd
  let u (i : ℕ) := applyGraph g (nat i)
  have t {k : ℕ} {a : Env k → ℕ} (ta : Number M a) :
      Term M fun v => u (a v) :=
    (Term.param mg).app ta h (fun _ _ => fg)
  let A := {i | u i ∈ D ∧ ∀ j < i, u j ≠ u i}
  have ma : A ∈ reals M := by
    have d : Definable M (fun v : Env 1 => num (v 0) ∈ A) := by
      have i := (first M 0).num h
      apply ((t i).mem (Term.param md)).and
      apply allNat h
      have j := (first M 1).num h
      exact ((j.mem i.lift).congr fun _ _ => nat_mem).imp ((t j).eq (t i.lift)).neg
    exact (realAbstraction h (fun _ : Env 0 => fun n => n ∈ A) d).closed
      Fin.elim0 (fun i => Fin.elim0 i)
  have hit (x : V) (hx : x ∈ D) : ∃ i ∈ A, u i = x := by
    have ex : ∃ i, u i = x := (cover x hx).imp fun _ p => fg.apply_eq p
    have he := Nat.find_spec ex
    refine ⟨Nat.find ex,⟨he.symm ▸ hx,fun j hj e => ?_⟩,he⟩
    exact Nat.find_min ex hj (e.trans he)
  have infinite : A.Infinite := by
    intro fin
    exact inf ((fin.image u).subset fun x hx => hit x hx)
  obtain ⟨p,mp,hp,ep⟩ := enumerate_real h ma infinite
  have mem (i : ℕ) : p i ∈ A := ep ▸ Set.mem_range_self i
  refine ⟨u ∘ p,omegaGraph_of_term h (t (apply_number h mp ((first M 0).num h))),?_,?_⟩
  · intro i j eq
    apply hp.injective
    rcases lt_trichotomy (p i) (p j) with hlt|heq|hlt
    · exact ((mem j).2 _ hlt eq).elim
    · exact heq
    · exact ((mem i).2 _ hlt eq.symm).elim
  · ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (mem i).1
    · intro hx
      obtain ⟨i,hi,e⟩ := hit x hx
      rw [← ep] at hi
      obtain ⟨j,rfl⟩ := hi
      exact ⟨j,e⟩

end Idempotent_Ultrafilters.Universe.BasisStructure
