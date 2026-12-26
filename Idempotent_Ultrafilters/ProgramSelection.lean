module

public import Idempotent_Ultrafilters.ProgramVectorPrimrec
public import Idempotent_Ultrafilters.ProgramArithmetic

/-! # Choosing specific numerical programs for a finite vocabulary -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


open List.Vector

theorem one_symbol {f : ℕ → ℕ} (h : Primrec f) :
    ∃ p, standard.unary p = f := by
  have d : Primrec fun v : List.Vector ℕ 1 => f (v.get 0) :=
    h.comp (Primrec.vector_get.comp .id (.const 0))
  obtain ⟨p,e⟩ := represent d
  refine ⟨p,funext fun i => ?_⟩
  have k := congrFun e (ofFn (v1 i))
  simp only [vector, get_ofFn] at k
  rw [show (ofFn (v1 i)).get = v1 i from funext (get_ofFn _)] at k
  exact k

theorem two_symbol {f : ℕ → ℕ → ℕ} (h : Primrec₂ f) :
    ∃ p, standard.binary p = f := by
  have d : Primrec fun v : List.Vector ℕ 2 => f (v.get 0) (v.get 1) :=
    h.comp (Primrec.vector_get.comp .id (.const 0)) (Primrec.vector_get.comp .id (.const 1))
  obtain ⟨p,e⟩ := represent d
  refine ⟨p,funext fun i => funext fun j => ?_⟩
  have k := congrFun e (ofFn (v2 i j))
  simp only [vector,get_ofFn] at k
  rw [show (ofFn (v2 i j)).get = v2 i j from funext (get_ofFn _)] at k
  exact k

namespace Vocabulary

variable {α β : Type} {v : List α} {read : α → β}

open scoped Classical

/-- Only the choice of names uses standard denotation. Once a program
has been chosen the only arithmetic available is its defining equations. -/
noncomputable def select (read : α → β) (v : List α) (f : β)
    (p : ∃ x, read x = f) : α :=
  if h : ∃ x ∈ v, read x = f then h.choose else p.choose

theorem correct (read : α → β) (v : List α) (f : β) (p : ∃ x, read x = f) :
    read (select read v f p) = f := by
  unfold select
  split
  · rename_i h
    exact h.choose_spec.2
  · exact p.choose_spec

theorem prescribed (ok : (v.map read).Nodup) {x : α} (hx : x ∈ v)
    {f : β} (eq : read x = f) (p : ∃ y, read y = f) :
    select read v f p = x := by
  have a : ∃ y ∈ v, read y = f := ⟨x,hx,eq⟩
  rw [select,dite_eq_left a]
  exact List.inj_on_of_nodup_map ok a.choose_spec.1 hx (a.choose_spec.2.trans eq.symm)

end Vocabulary

end Idempotent_Ultrafilters.Higher.PRCode
