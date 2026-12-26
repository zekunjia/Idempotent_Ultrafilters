module

public import Idempotent_Ultrafilters.ReflectFormula

/-!
# Reflection bounds for definable classes

Only the ambient universe satisfies set theory. A class inside it is
used solely as the domain of quantifiers. For testing an arbitrary
candidate bound, elements of the bound need not belong to the class;
when constructing a bound, we can require that they all do.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Reflection

open ForcingName

variable {M N : Set V} {k n : ℕ}

section

variable (sub : N ⊆ M)
    (test : ∀ {k : ℕ} {x : Env k → V}, Term M x → Definable M fun v => x v ∈ N)

include sub test

theorem relative_sat (φ : Formula n) {v : Env k → Env n} (hv : Terms M v) :
    Definable M fun w => φ.sat N (v w) := by
  induction φ generalizing k with
  | eq i j => exact (hv i).eq (hv j)
  | mem i j => exact (hv i).mem (hv j)
  | neg a ih => exact (ih hv).neg
  | and a b ih jh => exact (ih hv).and (jh hv)
  | ex a ih =>
    have t := first M k
    apply ((test t).and (ih (hv.weaken.cons t))).ex.congr
    intro v _
    simp only [Formula.sat,Fin.cons_zero,drop_cons]
    exact ⟨fun ⟨x,_,hx,e⟩ => ⟨x,hx,e⟩,fun ⟨x,hx,e⟩ => ⟨x,sub hx,hx,e⟩⟩

theorem relative_witness (φ : Formula (n+1)) : Test M (Witness N φ) := by
  intro k v y hv hy
  exact relative_sat sub test φ (hv.cons hy)

end

variable (h : TransitiveZF M) (sub : N ⊆ M)
    (test : ∀ {k : ℕ} {x : Env k → V}, Term M x → Definable M fun v => x v ∈ N)

include h sub test

/-- Guard the existential premise, rather than the witness itself:
the output bound in this test can be an arbitrary set. -/
theorem relative_ready_def {x y : Env k → V} (hx : Term M x) (hy : Term M y)
    (φ : Formula n) : Definable M fun v => Ready N (x v) (y v) φ := by
  apply ready_def_of_bounds hx
  intro m a
  let Q (v : Env m) (z : V) :=
    (∃ u ∈ N, Witness N a v u) ∧ Witness N a v z
  have d : Test M Q := by
    intro k v z hv hz
    exact (relative_sat sub test (.ex a) hv).and (relative_witness sub test a hv hz)
  apply (bounds_def h d hx hy).congr
  intro w _
  constructor
  · intro b v e ex
    obtain ⟨u,hu,ok⟩ := ex
    obtain ⟨z,hz,_,p⟩ := b v e ⟨u,sub hu,⟨u,hu,ok⟩,ok⟩
    exact ⟨z,hz,p⟩
  · rintro b v e ⟨_,_,ex,_⟩
    obtain ⟨z,hz,p⟩ := b v e ex
    exact ⟨z,hz,ex,p⟩

theorem relative_ready_exists {X : V} (hx : X ∈ M) (φ : Formula n) :
    ∃ Y ∈ M, (∀ z ∈ Y, z ∈ N) ∧ Ready N X Y φ := by
  apply ready_exists_of_bounds h
  intro m a
  have d : Test M (fun v z => z ∈ N ∧ Witness N a v z) := by
    intro k v z hv hz
    exact (test hz).and (relative_witness sub test a hv hz)
  obtain ⟨U,mu,b⟩ := witnesses h (P := fun v z => z ∈ N ∧ Witness N a v z) d hx
  obtain ⟨Y,my,ey⟩ := (test (first M 0)).separate h mu
  refine ⟨Y,my,fun _ e => ((ey _).mp e).2,?_⟩
  rintro v e ⟨u,hu,p⟩
  obtain ⟨z,hz,ez,ok⟩ := b v e ⟨u,sub hu,hu,p⟩
  exact ⟨z,(ey _).mpr ⟨hz,ez⟩,ok⟩

end Idempotent_Ultrafilters.Universe.Reflection
