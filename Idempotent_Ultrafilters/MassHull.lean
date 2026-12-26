module

public import Idempotent_Ultrafilters.MassLattice
public import Idempotent_Ultrafilters.MassConstant

/-! # The finite-join closure inside all upper bounds -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName Set

variable {M : Set V} {d : Space M} {A B U s t : V}

def Event (d : Space M) (s : V) := s ∈ M ∧ Stream d.C d.w s

def Upper (d : Space M) (A t : V) := ∀ s ∈ A, Below d.w s t

def Least (d : Space M) (A s : V) :=
  d.Event s ∧ d.Upper A s ∧ ∀ t, d.Event t → d.Upper A t → Below d.w s t

def UpperHull (d : Space M) (A U : V) : Prop :=
  ∀ s, s ∈ U ↔ d.Event s ∧ ∀ t, d.Event t → d.Upper A t → Below d.w s t

theorem Event.join (a : d.Event s) (b : d.Event t) : d.Event (Mass.join s t) :=
  ⟨(join_term d.model (Term.param a.1) (Term.param b.1)).closed Fin.elim0
    (fun i => Fin.elim0 i), a.2.join b.2 d.model d.alg d.charge⟩

theorem UpperHull.join (e : d.UpperHull A U) (a : s ∈ U) (b : t ∈ U) :
    Mass.join s t ∈ U := by
  obtain ⟨as',au⟩ := (e _).mp a
  obtain ⟨bs,bu⟩ := (e _).mp b
  exact (e _).mpr ⟨as'.join bs,fun u he hu =>
    (au u he hu).join (bu u he hu) d.model d.alg d.charge as'.2 bs.2 he.2⟩

theorem UpperHull.includes (e : d.UpperHull A U) (ok : ∀ t ∈ A, d.Event t) : A ⊆ U :=
  fun t ht => (e _).mpr ⟨ok t ht,fun _ _ hu => hu t ht⟩

theorem UpperHull.nonempty (e : d.UpperHull A U) : ∃ s, s ∈ U := by
  have a := d.alg.diff _ d.alg.univ _ d.alg.univ
  have emp : d.X \ d.X = ∅ := by ext z; simp
  rw [emp] at a
  refine ⟨_,(e _).mpr ⟨⟨constant_mem d.model d.model.empty,
    constant_stream d.model d.alg d.charge a⟩,?_⟩⟩
  intro t _ _
  apply Below.of_subset d.model d.charge
  intro i z hz
  rw [readAt_constant] at hz
  exact (ZFSet.notMem_empty z hz).elim

end Idempotent_Ultrafilters.Universe.Mass.Space
