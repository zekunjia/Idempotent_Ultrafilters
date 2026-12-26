module

public import Idempotent_Ultrafilters.UniverseHeredSmallClosure

/-! # Internal graphs of hereditarily countable values -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V}

theorem HeredSmall.omegaGraph (h : TransitiveZF M) (hc : InternalChoice M) {f : ℕ → V}
    (mf : omegaGraph f ∈ M) (hf : ∀ i, HeredSmall M (f i)) :
    HeredSmall M (omegaGraph f) := by
  apply HeredSmall.mk h hc mf
  · have n := (first M 0).num h
    exact SmallSet.by_term h (f := fun i => ZFSet.pair (nat i) (f i))
      (n.pair (Diagonal.term h mf n) h) fun _ e => mem_omegaGraph.mp e
  · intro z hz
    obtain ⟨i,rfl⟩ := mem_omegaGraph.mp hz
    exact HeredSmall.pair h hc ((HeredSmall.omega h).down (nat_mem_omega i)) (hf i)

/-- If each value of an internal sequence has some hereditarily small
code, one such sequence of codes is itself hereditarily small. -/
theorem choose_hered (h : TransitiveZF M) (hc : InternalChoice M)
    {g : V → V} (hg : Endomap M g) {f : ℕ → V} (mf : omegaGraph f ∈ M)
    (cover : ∀ i, ∃ c, HeredSmall M c ∧ g c = f i) :
    ∃ c : ℕ → V, HeredSmall M (omegaGraph c) ∧ ∀ i, g (c i) = f i := by
  let P (i : ℕ) (c : V) := HeredSmall M c ∧ g c = f i
  have d : Definable M (fun v : Env 2 => P (num (v 0)) (v 1)) := by
    have c := Term.var M (1 : Fin 2)
    exact (heredSmall_def h c).and ((hg c).eq (Diagonal.term h mf ((first M 1).num h)))
  have total (i : ℕ) : ∃ c ∈ M, P i c := by
    obtain ⟨c,sm,eq⟩ := cover i
    exact ⟨c,sm.mem h,sm,eq⟩
  obtain ⟨c,mc,ec⟩ := choose_sequence h (hc.dependentChoice h) d total
  exact ⟨c,HeredSmall.omegaGraph h hc mc (fun i => (ec i).1),fun i => (ec i).2⟩

end Idempotent_Ultrafilters.Universe
