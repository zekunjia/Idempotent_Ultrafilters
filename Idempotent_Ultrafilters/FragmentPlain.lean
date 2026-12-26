module

public import Idempotent_Ultrafilters.FragmentBase
public import Idempotent_Ultrafilters.BasisStructureEncode
public import Idempotent_Ultrafilters.BasisStructureSound
public import Idempotent_Ultrafilters.CountReflect

/-!
# Plain real relations from finite fragments of set theory

One sentence enforces both the validity of a defining test and the extra
property needed of a witness domain. Adding this sentence to the test
lets us use arbitrary transitive domains on decoding, while reflection
supplies internally countable domains in the other direction.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fragment

open ForcingName Filter

variable {M : Set V} {P : Set V → V → V → Prop} {R : Bases.OrderRel}

/-- Conjoin a valid fragment sentence with a test of arbitrary arity.
This makes the extra assumption effective even when the domain comes
from an arbitrary code and need not satisfy every ZF axiom. -/
theorem Test.guard {n : ℕ} {T : Set V → Env n → Prop} {Q : Set V → Prop}
    (t : Test T) (s : ∀ᶠ D in fragments, Q D) :
    ∃ φ : Formula n,
      (∀ D, TransitiveZF D → ∀ v, (∀ i, v i ∈ D) → T D v → φ.sat D v) ∧
      (∀ D, Down D → ∀ v, (∀ i, v i ∈ D) → φ.sat D v → Q D ∧ T D v) := by
  obtain ⟨ψ,e⟩ := t
  obtain ⟨σ,valid,holds⟩ := s.and e
  have shift (D : Set V) (v : Env n) :
      (subst σ Fin.elim0).sat D v ↔ σ.sat D Fin.elim0 := by
    rw [sat_subst,show v ∘ Fin.elim0 = (Fin.elim0 : Env 0) from Subsingleton.elim _ _]
  refine ⟨(subst σ Fin.elim0).and ψ,?_,?_⟩
  · intro D h v hv ht
    exact ⟨(shift D v).mpr (valid D h),(at_zf e h v hv).mp ht⟩
  · intro D tr v hv p
    have z := holds D tr ((shift D v).mp p.1)
    exact ⟨z.1,(z.2 v hv).mpr p.2⟩

private noncomputable def marks (X Y : Set ℕ) : Env 2 :=
  Fin.cons (real X) (Fin.cons (real Y) Fin.elim0)

private theorem marks_mem {D : Set V} {X Y : Set ℕ} (mx : real X ∈ D) (my : real Y ∈ D) :
    ∀ i, marks X Y i ∈ D :=
  Definable.cons_mem mx (Definable.cons_mem my (fun i => Fin.elim0 i))

/-- A relation complete in the ambient model and sound in a fixed
fragment is parameter-free definable over the real sort of that model. -/
theorem plain (h : TransitiveZF M) (hc : DependentChoice M)
    (t : Test (fun D (v : Env 2) => P D (v 0) (v 1)))
    (s : ∀ᶠ D in fragments, ∀ X, real X ∈ D → ∀ Y, real Y ∈ D →
      P D (real X) (real Y) → R X Y)
    (c : ∀ X ∈ reals M, ∀ Y ∈ reals M, R X Y → P M (real X) (real Y)) :
    Mixed.PlainOrderOn (reals M) R := by
  obtain ⟨φ,complete,sound⟩ := t.guard s
  obtain ⟨ψ,p,e⟩ := BasisStructure.plain h φ
  refine ⟨ψ,p,fun X mx Y my => Iff.trans ?_ (e X mx Y my)⟩
  constructor
  · intro r
    have ok := complete M h (marks X Y) (marks_mem mx my) (c X mx Y my r)
    obtain ⟨D,md,tr,sd,hn,hx,hy,hp⟩ := count_reflect h hc mx my φ ok
    exact BasisStructure.encode h md tr sd hn hx hy φ hp
  · intro rep
    obtain ⟨D,tr,hx,hy,hp⟩ := rep.sound
    obtain ⟨q,r⟩ := sound D (fun _ _ hu hv => tr _ hu _ hv)
      (marks X Y) (marks_mem hx hy) hp
    exact q X hx Y hy r

/-- If every predecessor of Y is present in every suitable fragment
witnessing Y, a single reflected domain enumerates the initial segment.
Extra values in the enumeration are allowed. -/
theorem initial_segments (h : TransitiveZF M) (hc : DependentChoice M)
    (t : Test (fun D (v : Env 2) => P D (v 0) (v 1)))
    (s : ∀ᶠ D in fragments, ∀ Y, real Y ∈ D → P D (real Y) (real Y) →
      ∀ X ∈ reals M, R X Y → real X ∈ D)
    (c : ∀ Y ∈ reals M, P M (real Y) (real Y)) :
    ∀ Y ∈ reals M, ∃ f : ℕ → Set ℕ, omegaGraph (fun i => real (f i)) ∈ M ∧
      ∀ X ∈ reals M, R X Y → ∃ i, f i = X := by
  obtain ⟨φ,complete,sound⟩ := t.guard s
  intro Y my
  have ok := complete M h (marks Y Y) (marks_mem my my) (c Y my)
  obtain ⟨D,_,tr,⟨g,mg,fg,cover⟩,_,hy,_,hp⟩ := count_reflect h hc my my φ ok
  obtain ⟨q,r⟩ := sound {z | z ∈ D} (fun _ _ hu hv => tr.mem_trans hv hu)
    (marks Y Y) (marks_mem hy hy) hp
  let f (i : ℕ) := asReal (applyGraph g (nat i))
  have mf : omegaGraph (fun i => real (f i)) ∈ M :=
    omegaGraph_of_term h (((Term.param mg).app ((first M 0).num h) h (fun _ _ => fg)).toReal h)
  refine ⟨f,mf,fun X mx rel => ?_⟩
  obtain ⟨i,hi⟩ := cover _ (q Y hy r X mx rel)
  exact ⟨i,by simp only [f,fg.apply_eq hi,asReal_real]⟩

end Idempotent_Ultrafilters.Universe.Fragment
