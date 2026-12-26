module

public import Idempotent_Ultrafilters.SequenceSite
public import Idempotent_Ultrafilters.UniverseArrays
public import Idempotent_Ultrafilters.UniverseTrackDiagonal

/-!
# Recovering the enumerated objects of a membership code

The transitive set enumerated by the code need not be known in the
receiving universe. Work inside its class of hereditarily countable
objects. The range of the largest simulation there is transitive and
internally countable, so the members of a new value suffice to recover
that value in the same class.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.CountableCode

open ForcingName

variable {M : Set V} {X : V} {E : Set ℕ} {F : ℕ → V}

theorem recover (h : TransitiveZF M) (he : E ∈ reals M)
    (tr : X.IsTransitive) (cover : ∀ x ∈ X, ∃ i, F i = x)
    (edge : ∀ i j, Bases.cell i j ∈ E ↔ F i ∈ F j) :
    ∃ C ∈ M, Functional C ∧ ∀ x ∈ X, ∀ i, F i = x → ZFSet.pair (nat i) x ∈ C := by
  obtain ⟨H,mH,spec⟩ := hered_set h
  have tH : H.IsTransitive := fun _ hx _ hy =>
    (spec _).mpr (((spec _).mp hx).down hy)
  obtain ⟨C,mc,sim,law⟩ := largest h he mH tH
  have fn : Functional C := by
    intro a x y hax hay
    obtain ⟨ha,hx,_⟩ := (law _ _).mp hax
    have hy := ((law _ _).mp hay).2.1
    obtain ⟨i,rfl⟩ := mem_omega.mp ha
    exact sim.unique tH sim hx hy hax hay
  have test : Definable M fun v : Env 1 => ∃ i, ZFSet.pair (nat i) (v 0) ∈ C := by
    apply exNat h
    exact (Term.param mc).relation ((first M 1).num h) (first M 0).weaken h
  obtain ⟨A,ma,ea⟩ := test.separate h mH
  have ta : A.IsTransitive := by
    intro x hx y hy
    obtain ⟨hx,i,hi⟩ := (ea _).mp hx
    obtain ⟨j,_,hj⟩ := (sim i x hx hi).2 y hy
    exact (ea _).mpr ⟨tH.subset_of_mem hx hy,j,hj⟩
  have sa : SmallSet M A := ⟨C,mc,fn,fun _ hx => ((ea _).mp hx).2⟩
  refine ⟨C,mc,fn,?_⟩
  intro x hx i hi
  induction x using ZFSet.inductionOn generalizing i with
  | h x ih =>
    have pred (j : ℕ) (hj : Bases.cell j i ∈ E) :
        F j ∈ x ∧ ZFSet.pair (nat j) (F j) ∈ C := by
      have hy := (edge _ _).mp hj
      rw [hi] at hy
      exact ⟨hy,ih _ hy (tr.subset_of_mem hx hy) _ rfl⟩
    have hit (y : V) (hy : y ∈ x) :
        ∃ j, Bases.cell j i ∈ E ∧ ZFSet.pair (nat j) y ∈ C := by
      have hy' := tr.subset_of_mem hx hy
      obtain ⟨j,rfl⟩ := cover _ hy'
      exact ⟨j,(edge _ _).mpr (by rwa [hi]),ih _ hy hy' _ rfl⟩
    have sub : x ⊆ A := by
      intro y hy
      obtain ⟨j,_,hj⟩ := hit _ hy
      exact (ea _).mpr ⟨((law _ _).mp hj).2.1,j,hj⟩
    have mx : x ∈ M := by
      have eq : Incidence.row A C E i = x := by
        apply ZFSet.ext
        intro z
        rw [Incidence.row,ZFSet.mem_sep]
        constructor
        · rintro ⟨_,j,hj,rfl⟩
          rw [fn.apply_eq (pred j hj).2]
          exact (pred j hj).1
        · intro hz
          obtain ⟨j,hj,ej⟩ := hit z hz
          exact ⟨sub hz,j,hj,fn.apply_eq ej⟩
      have r := (Incidence.row_term h ma mc fn he).closed
        (fun _ => nat i) (fun _ => nat_mem_model h i)
      simpa only [num_nat,eq] using r
    rw [law,num_nat]
    exact ⟨nat_mem_omega _,(spec x).mpr (HeredSmall.of_subset h mx ma sa ta sub),
      extend h mc sim mx ⟨fun j hj => ⟨F j,pred j hj⟩,hit⟩⟩

end Idempotent_Ultrafilters.Universe.CountableCode
