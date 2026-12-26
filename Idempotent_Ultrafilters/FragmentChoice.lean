module

public import Idempotent_Ultrafilters.FragmentSelect

/-! # Internal choice on a constructible domain -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fragment

open ForcingName Set RelativeL

variable {M : Set V} {x y b : V}

def SelectionPair (M : Set V) (b p : V) :=
  ∃ x ∈ M, Select M b x ∧ p = ZFSet.pair b x

theorem selection_def (h : TransitiveZF M) :
    Definable M (fun v : Env 2 => SelectionPair M (v 1) (v 0)) := by
  have d : Test fun N (v : Env 2) => SelectionPair N (v 1) (v 0) := by
    unfold SelectionPair
    apply exValue
    have a := (Expr.var (1 : Fin 2)).weaken
    have b := (Expr.var (0 : Fin 2)).weaken
    exact (select_test a (top 2)).and (b.eq (a.pair (top 2)))
  obtain ⟨φ,e⟩ := d
  refine ⟨0,Fin.elim0,fun i => Fin.elim0 i,φ,fun v hv => ?_⟩
  have eq : Fin.append v (Fin.elim0 : Env 0) = v := funext (Fin.append_left v Fin.elim0)
  rw [eq]
  exact at_zf e h v hv

theorem selection_unique (h : TransitiveZF M) (hl : build M ∅ = M)
    (mb : b ∈ M) (ne : ∃ x, x ∈ b) : ∃! p, p ∈ M ∧ SelectionPair M b p := by
  obtain ⟨x,a⟩ := select_exists h hl mb ne
  have mx := h.transitive mb a.1
  refine ⟨_,⟨(at_zf closed h).pairs b mb x mx,x,mx,a,rfl⟩,?_⟩
  rintro _ ⟨_,y,_,d,rfl⟩
  rw [d.unique h mb a]

theorem constructible_choice (h : TransitiveZF M) (hl : build M ∅ = M) :
    InternalChoice M := by
  intro B mb ne
  obtain ⟨g,mg,mem⟩ := (selection_def h).replace h mb
    (fun b e => selection_unique h hl (h.transitive mb e) (ne b e))
  have spec {x y} (a : ZFSet.pair x y ∈ g) : x ∈ B ∧ Select M x y := by
    obtain ⟨_,b,e,z,_,d,eq⟩ := (mem _).mp a
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    exact ⟨e,d⟩
  refine ⟨g,mg,?_,?_⟩
  · intro x y z a d
    exact (spec a).2.unique h (h.transitive mb (spec a).1) (spec d).2
  · intro b e
    have t := h.transitive mb e
    obtain ⟨x,d⟩ := select_exists h hl t (ne b e)
    have mx := h.transitive t d.1
    exact ⟨x,d.1,(mem _).mpr ⟨(at_zf closed h).pairs b t x mx,b,e,x,mx,d,rfl⟩⟩

end Idempotent_Ultrafilters.Universe.Fragment
