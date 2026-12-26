module

public import Idempotent_Ultrafilters.CollapseLocal

/-! # Bounded tables of decisions for sets of integers -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Collapse

variable {D : Set V} {K : V} {G : Set (P K)}

theorem bit_book (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
    (hg : (site h e.height).GroundGeneric G) {A : Set ℕ}
    (ha : A ∈ reals ((site h e.height).ext G)) :
    ∃ a ∈ K, ∃ R ∈ M, ∀ i : V, i ∈ real A ↔
      ∃ p ∈ G, (∀ z ∈ (decode K p).val, Row a z) ∧ i ∈ ZFSet.omega ∧
        ZFSet.pair (decode K p).val i ∈ R := by
  let S := site h e.height
  obtain ⟨x,hx,ex⟩ := (S.mem_ext G _).mp ha
  obtain ⟨a,ha',hd⟩ := local_decisions e h hc hg hx
  obtain ⟨R,hr,er⟩ := relation_set h S.inside h.infinity
    (R := fun p i => S.memberAt p (S.standard i) x)
    (S.memberAt_def h (first M 1) (S.standard_term h (first M 0).weaken) (Term.param hx))
  refine ⟨a,ha',R,hr,?_⟩
  intro i
  rw [← ex]
  constructor
  · intro hi
    have ho := real_subset_omega A (ex ▸ hi)
    obtain ⟨n,rfl⟩ := mem_omega.mp ho
    obtain ⟨p,hp,hs,ht⟩ := hd n
    exact ⟨p,hp,hs,ho,(er _).mpr ⟨_,S.point p,_,ho,(S.bit_value h hg hx hp ht).mp hi,rfl⟩⟩
  · rintro ⟨p,hp,_,ho,he⟩
    obtain ⟨n,rfl⟩ := mem_omega.mp ho
    obtain ⟨u,_,v,_,ht,eq⟩ := (er _).mp he
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    exact (S.bit_value h hg hx hp (Or.inl ht)).mpr ht

theorem supported {a z : V} (p : P K) (he : z = (decode K p).val) :
    (∀ u ∈ z, Row a u) ↔ ∃ q : P a, (decode a q).val = z := by
  subst z
  constructor
  · intro h
    let q : Condition a := ⟨_,(decode K p).fin,(decode K p).graph,h⟩
    exact ⟨(decode a).symm q,by rw [Equiv.apply_symm_apply]⟩
  · rintro ⟨q,e⟩
    rw [← e]
    exact (decode a q).row

end Collapse

end Idempotent_Ultrafilters.Universe
