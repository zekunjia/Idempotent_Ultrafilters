module

public import Idempotent_Ultrafilters.MahloReflectionBase

/-!
# Canonicity of inaccessible cuts

At a fixed height there is only one closed cut. Indeed a set in the
smaller cut has an internal enumeration indexed below the larger height.
Once its members are in the larger cut, the restricted enumeration also
lies there. Thus every cut is the union below its canonical layer.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Hierarchy

variable {M D D' : Set V} {K a d : V}

theorem InaccessibleCut.mono (e : InaccessibleCut M D K) (s : InaccessibleCut M D' a)
    (h : TransitiveZF M) (hc : InternalChoice M) (le : a ⊆ K) : D' ⊆ D := by
  intro X hx
  induction X using ZFSet.inductionOn with
  | h X ih =>
    obtain ⟨i,hi,f,mf,fn,cov⟩ := s.belowSize h hc hx
    have di := ((e.ordinals i).mp (le hi)).1
    obtain ⟨g,mg,eg⟩ := relation_set h (e.part di) (s.part hx)
      (R := fun n y => ZFSet.pair n y ∈ f)
      ((Term.param mf).relation (first M 1) (first M 0).weaken h)
    have sub : g ⊆ f := by
      intro z hz
      obtain ⟨_,_,_,_,p,rfl⟩ := (eg _).mp hz
      exact p
    have core : g ∈ D := by
      apply e.closed _ di _ mg (fun _ _ _ p q => fn (sub p) (sub q))
      intro z hz
      obtain ⟨n,hn,y,hy,_,rfl⟩ := (eg _).mp hz
      exact ⟨_,hn,y,ih _ hy (s.core.transitive hx hy),rfl⟩
    apply e.subsets h (e.core.unions _ (e.core.unions _ core)) (s.part hx)
    intro y hy
    obtain ⟨n,hn,p⟩ := cov y hy
    have ng : ZFSet.pair n y ∈ g := (eg _).mpr ⟨n,hn,y,hy,p,rfl⟩
    have ny : ({n,y} : V) ∈ ZFSet.sUnion g :=
      ZFSet.mem_sUnion.mpr ⟨_,ng,ZFSet.mem_pair.mpr (Or.inr rfl)⟩
    exact ZFSet.mem_sUnion.mpr ⟨_,ny,ZFSet.mem_pair.mpr (Or.inr rfl)⟩

theorem InaccessibleCut.unique (e : InaccessibleCut M D K) (s : InaccessibleCut M D' K)
    (h : TransitiveZF M) (hc : InternalChoice M) : D = D' :=
  Set.Subset.antisymm (s.mono e h hc (fun _ p => p)) (e.mono s h hc (fun _ p => p))

theorem InaccessibleCut.stage (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) :
    ∃ d, LimitStage M K d ∧ ∀ x, x ∈ D ↔ x ∈ ZFSet.sUnion d := by
  have s := e.strongLimit h hc
  obtain ⟨T,ht,kt⟩ := bounded h e.height
  obtain ⟨d,hd⟩ := exists_least (P := fun x Z => x ∈ Z) (X := T) (x := K) ⟨ht,kt⟩
  have eq := index_of_least h e.ordinal hd
  have small : ∀ U ∈ d, Layer M U → BelowSize M K U := by
    intro U hu hl
    apply s.small_layer h hc hl
    rw [← eq]
    exact hl.index_strict h hu
  refine ⟨d,⟨s,h,hd.1.1,eq,small⟩,?_⟩
  rw [e.unique (s.core h hd.1.1 eq small) h hc]
  exact fun _ => Iff.rfl

end Idempotent_Ultrafilters.Universe
