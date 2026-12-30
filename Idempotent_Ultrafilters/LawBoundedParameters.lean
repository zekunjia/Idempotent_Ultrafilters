module

public import Idempotent_Ultrafilters.TransferExtraCodes

/-!
# Bounded codes for a whole internal power set

The small forcing has a ground set of labels. In an intermediate model
with an inaccessible height, one bounded parameter suffices to recover
every subset in that model of any fixed ground set below the cut.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N U D : Set V} {K A : V}

theorem InaccessibleCut.power_code (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (n : TransitiveZF N) (mn : M ⊆ N) (s : StrongLimit N K)
    (da : A ∈ D) :
    ∃ a ∈ K, ∃ b ∈ N, b ⊆ a ∧
      ∀ U : Set V, TransitiveZF U → M ⊆ U → b ∈ U → ∀ X ∈ N, X ⊆ A → X ∈ U := by
  have ma := e.part da
  obtain ⟨P,mp,pow⟩ := n.power _ (mn ma)
  have sm : BelowSize N K A := by
    obtain ⟨i,hi,f,mf,fn,cov⟩ := e.belowSize h hc da
    exact ⟨i,hi,f,mn mf,fn,cov⟩
  obtain ⟨i,hi,f,mf,fn,cov⟩ := s.power n sm mp (fun X hx => ((pow X).mp hx).2)
  have di := ((e.ordinals _).mp hi).1
  obtain ⟨C,dc,ec⟩ := e.cross h di da
  obtain ⟨R,mr,er⟩ := relation_set n (mn (e.part di)) (mn ma)
    (R := fun j y => y ∈ applyGraph f j)
    ((first N 0).weaken.mem ((Term.param mf).app (first N 1) n (fun _ _ => fn)))
  have sub : R ⊆ C := by
    intro z hz
    obtain ⟨j,hj,y,hy,_,rfl⟩ := (er _).mp hz
    exact (ec _).mpr ⟨_,hj,_,hy,rfl⟩
  obtain ⟨a,ha,b,mb,sb,recov⟩ := (e.belowSize h hc dc).subset_code e.height n mn mr sub
  refine ⟨a,ha,b,mb,sb,fun U hu mu bu X mx sx => ?_⟩
  obtain ⟨j,hj,p⟩ := cov X ((pow X).mpr ⟨mx,sx⟩)
  have rel := recov U hu mu bu
  have ju := mu (h.transitive (e.part di) hj)
  obtain ⟨Y,my,ey⟩ := ((Term.param rel).relation (Term.param ju) (first U 0) hu).separate
    hu (mu ma)
  have eq : Y = X := by
    ext y
    rw [ey,er]
    constructor
    · rintro ⟨_,k,_,z,_,yz,eq⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
      rwa [fn.apply_eq p] at yz
    · intro hy
      exact ⟨sx hy,_,hj,_,sx hy,(fn.apply_eq p).symm ▸ hy,rfl⟩
  exact eq ▸ my

/-- Agreement on subsets of ordinals gives equality for a reflecting
inner class with choice. The ordinal covers are chosen in the inner
class, not the outer model. -/
theorem RelativeL.Reflecting.eq_of_subsets (r : RelativeL.Reflecting N U)
    (u : TransitiveZF U) (cu : InternalChoice U)
    (same : ∀ a ∈ U, a.IsOrdinal → ∀ b ∈ N, b ⊆ a → b ∈ U) : N = U := by
  refine Set.Subset.antisymm ?_ r.sub
  intro X mx
  induction X using ZFSet.inductionOn with
  | h X ih =>
    obtain ⟨Y,my,bound⟩ := r.bound mx
    have sy : X ⊆ Y := fun y hy => bound y hy (ih y hy (r.ambient.transitive mx hy))
    obtain ⟨L,ml,ord⟩ := cu.wellOrder u my
    obtain ⟨a,ma,oa,f,mf,fn,cov⟩ := ord.ordinal_cover u my ml
    have sm : BelowSize U (insert a a) Y := ⟨a,ZFSet.mem_insert _ _,f,mf,fn,cov⟩
    obtain ⟨j,hj,b,mb,sb,read⟩ := sm.subset_code (insert_mem u ma ma) r.ambient r.sub mx sy
    exact read U u (Set.Subset.refl _) (same _ (insert_mem u ma ma) (ZFSet.isOrdinal_succ oa)
      _ mb (fun _ p => (ZFSet.isOrdinal_succ oa).mem_trans (sb p) hj))

end Idempotent_Ultrafilters.Universe
