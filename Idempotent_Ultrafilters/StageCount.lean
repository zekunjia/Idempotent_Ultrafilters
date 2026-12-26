module

public import Idempotent_Ultrafilters.StageBook

/-! # Enumerating real outputs without choosing representatives -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

theorem TableReads.enumerate (h : TransitiveZF M) {U B A : V} (hu : U ∈ M) (ha : A ∈ M)
    (har : ∀ x ∈ A, x ⊆ ZFSet.omega) (hs : SmallSet M B)
    (hw : ∀ x ∈ A, ∃ T ∈ B, TableReads U T x) : SmallSet M A := by
  obtain ⟨f,hf,hfun,hf'⟩ := hs
  let R (i x : V) := TableReads U (applyGraph f i) x
  have hd : Definable M (fun v : Env 2 => R (v 0) (v 1)) :=
    table_reads_def h hu ((Term.param hf).app (first M 1) h (fun _ _ => hfun))
      (first M 0).weaken
  obtain ⟨g,hg,eg⟩ := relation_set h h.infinity ha hd
  refine ⟨g,hg,?_,?_⟩
  · intro i x y ex ey
    obtain ⟨j,_,a,ha',ea,e⟩ := (eg _).mp ex
    obtain ⟨u,_,b,hb',eb,t⟩ := (eg _).mp ey
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp t
    apply ZFSet.ext
    intro n
    exact ⟨fun hn => (eb n (har _ ha' hn)).mpr ((ea n (har _ ha' hn)).mp hn),
      fun hn => (ea n (har _ hb' hn)).mpr ((eb n (har _ hb' hn)).mp hn)⟩
  · intro x hx
    obtain ⟨T,ht,et⟩ := hw x hx
    obtain ⟨i,ei⟩ := hf' T ht
    exact ⟨i,(eg _).mpr ⟨_,nat_mem_omega i,_,hx,by unfold R; rwa [hfun.apply_eq ei],rfl⟩⟩

end Idempotent_Ultrafilters.Universe
