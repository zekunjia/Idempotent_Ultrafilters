module

public import Idempotent_Ultrafilters.PureTable
public import Idempotent_Ultrafilters.PureAdjust
public import Idempotent_Ultrafilters.RawSeqDecisions

/-! # Reading a sequence of ground labels along one reservoir -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Pure

open Set

variable {w F : Mixed.Family} {D : V} {s A : Set ℕ}

variable {W u : V} {X : Set ℕ}

theorem read_decisions (h : TransitiveZF M) (hc : InternalChoice M)
    (hw : family w ∈ M) (hs : SelectiveOn M w) (hW : W ∈ M) (hu : u ∈ M)
    (hx : Pseudo w X) {p : Cond M w} (hp : p ∈ through M w X)
    {g : ℕ → V} (he : (site h hw).value (through M w X) u = omegaGraph g)
    (hG : ∀ n, g n ∈ W) :
    ∃ A ∈ w, p ∈ through M w A ∧ ∃ f, omegaGraph f ∈ M ∧
      ∀ n, ∃ q ∈ through M w A, q ≤ p ∧ (site h hw).DecidesAt u W n q (f n) := by
  let S := site h hw
  have gen := generic h hc hw hs hx
  obtain ⟨t,ht,d,unique⟩ := S.sequence_decisions h hu hW gen he hG
  obtain ⟨r,_,rp,rt⟩ := gen.1.common hp ht
  obtain ⟨T,hT,iffT⟩ := S.decision_table h hu hW
  have mk (n) (q : Cond M w) (z) : Mark T n q z ↔ S.DecidesAt u W n q z := iffT n q z
  obtain ⟨A,ha,hr,hit⟩ := table_fusion h hc hw hs hW hT r (by
    intro n q le
    obtain ⟨b,l,z,e⟩ := d n q (le.trans rt)
    exact ⟨b,l,z,e.1,(mk _ _ _).mpr e⟩)
  have fil := through_filter h hs.1 (large_infinite h hs.1 ha)
  obtain ⟨f,hf,read⟩ := table_graph h hw hW hT r (hs.1.subset ha) hit (by
    intro n a hat ar b hbt _ x _ y _ ax by'
    obtain ⟨z,_,za,zb⟩ := fil.common hat hbt
    exact unique n z (za.trans (ar.trans rt)) x y
      (S.decidesAt_mono za ((mk _ _ _).mp ax))
      (S.decidesAt_mono zb ((mk _ _ _).mp by')))
  refine ⟨A,ha,fil.upward hr rp,f,hf,fun n => ?_⟩
  obtain ⟨q,hq,l,_,m⟩ := read n
  exact ⟨q,hq,l.trans rp,(mk _ _ _).mp m⟩

end Pure

end Idempotent_Ultrafilters.Universe
