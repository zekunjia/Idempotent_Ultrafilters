module

public import Idempotent_Ultrafilters.LawReindexExpress

/-! # Compiling finite dependence patterns -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.Express

open ForcingName Set MeasureTheory Filter Circuit
open scoped Classical

set_option synthInstance.maxSize 512

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

theorem seed (d : System N W v R) (i : ℕ) : d.Express {y | y (.inl i) = true} := by
  obtain ⟨P,op,p⟩ := Program.atom d.model 1 i le_rfl
  refine ⟨P,1,?_⟩
  rw [P.result d 1,Circuit.step,op,p]
  exact (d.seed_visible i).meaning

theorem zero (d : System N W v R) : d.Express ∅ := by
  obtain ⟨P,op,_⟩ := Program.atom d.model 0 0 (by decide)
  refine ⟨P,1,?_⟩
  rw [P.result d 1,Circuit.step,op]
  exact d.visible_empty.meaning

variable {d : System N W v R}
  (nor : ∀ x : ℕ → V, omegaGraph x ∈ N → ∀ P : ℕ → Set (Sheet d.B),
    (∀ i, d.Meaning (x i) (P i)) → (∀ i, d.Express (P i)) → d.Express (⋃ i, P i)ᶜ)

include nor

private theorem compl {A : Set (Sheet d.B)} (a : d.Express A) : d.Express Aᶜ := by
  obtain ⟨P,k,m⟩ := a
  simpa only [iUnion_const] using nor _ (constant_mem d.model m.event.1)
    (fun _ => A) (fun _ => m) (fun _ => ⟨P,k,m⟩)

private theorem union {A B : Set (Sheet d.B)} (a : d.Express A) (b : d.Express B) :
    d.Express (A ∪ B) := by
  obtain ⟨P,k,m⟩ := a
  obtain ⟨Q,j,n⟩ := b
  let x := fun i : ℕ => if i = 0 then readAt (P.values d) k else readAt (Q.values d) j
  let U := fun i : ℕ => if i = 0 then A else B
  have h := d.model
  have mx : omegaGraph x ∈ N := omegaGraph_of_term h
    (switch_term h ((first N 0).num h) 0 (Term.param m.event.1) (Term.param n.event.1))
  have q := nor x mx U (fun i => by
    by_cases e : i = 0
    · simpa only [x,U,ite_eq_left e] using m
    simpa only [x,U,ite_eq_right e] using n) (fun i => by
      unfold U
      split
      · exact ⟨P,k,m⟩
      exact ⟨Q,j,n⟩)
  have eq : (⋃ i, U i) = A ∪ B := by
    ext y
    rw [mem_iUnion,mem_union]
    constructor
    · rintro ⟨i,hy⟩
      unfold U at hy
      split at hy
      · exact Or.inl hy
      exact Or.inr hy
    · exact fun e => e.elim (fun ha => ⟨0,ha⟩) (fun hb => ⟨1,hb⟩)
  simpa only [compl_compl,eq] using compl nor q

private theorem finiteOr {ι : Type*} [Finite ι] {P : ι → Sheet d.B → Prop}
    (u : ∀ i, d.Express {y | P i y}) : d.Express {y | ∃ i, P i y} := by
  have a (F : Set ι) (fin : F.Finite) : d.Express {y | ∃ i ∈ F, P i y} := by
    induction F,fin using Set.Finite.induction_on with
    | empty => simpa using zero d
    | @insert i s _ _ ih =>
      have eq : {y | ∃ j ∈ insert i s, P j y} = {y | P i y} ∪ {y | ∃ j ∈ s, P j y} := by
        ext y
        simp
      rw [eq]
      exact union nor (u i) ih
  simpa using a univ (Set.finite_univ)

private theorem finiteAnd {ι : Type*} [Finite ι] {P : ι → Sheet d.B → Prop}
    (u : ∀ i, d.Express {y | P i y}) : d.Express {y | ∀ i, P i y} := by
  have a := finiteOr nor (P := fun i y => ¬ P i y) (fun i => compl nor (u i))
  have eq : {y | ∃ i, ¬ P i y}ᶜ = {y | ∀ i, P i y} := by ext; simp
  rw [← eq]
  exact compl nor a

theorem pattern {A F : V} (ma : A ∈ d.stage.C) (fin : FiniteV F)
    (dep : Depends d.stage.X F A)
    (h : ∀ j : Member F, ∃ t, d.Meaning (constant (bit N (coords N d.H) j.val)) t ∧
      d.Express t) : ∃ Q, d.Meaning (constant A) Q ∧ d.Express Q := by
  have : Finite (Member F) := fin.to_subtype
  choose t e et using h
  choose p hp ep using fun j => (e j).repr
  refine ⟨_,(pattern_visible ma fin dep p hp).meaning,?_⟩
  let U := patterns A F
  have eq : {y | (fun j => Decidable.decide (y ∈ p j)) ∈ patterns A F} =
      {y | ∃ a : U, ∀ j, Decidable.decide (y ∈ p j) = a.val j} := by
    ext y
    constructor
    · exact fun ey => ⟨⟨_,ey⟩,fun _ => rfl⟩
    rintro ⟨a,r⟩
    exact show (fun j => Decidable.decide (y ∈ p j)) ∈ U by rw [funext r]; exact a.property
  rw [eq]
  apply finiteOr nor
  intro a
  apply finiteAnd nor
  intro j
  have b := (et j).congr (ep j)
  cases q : a.val j
  · simpa using (show d.Express {y | y ∉ p j} from compl nor b)
  simpa using b

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.Express
