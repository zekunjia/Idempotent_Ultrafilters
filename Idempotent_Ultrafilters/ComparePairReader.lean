module

public import Idempotent_Ultrafilters.CompareReader

/-! # One decision predicate for varying families and masks -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M N : Set V}

/-- Neither the ultrafilter nor the mask is a parameter of this
formula. Both may be obtained by evaluating a single forcing name. -/
theorem reader_pair_formula (h : TransitiveZF M) (hb : TransitiveZF N) (sub : N ⊆ M)
    {J : Mixed.Family} {x : V} (hx : x ∈ N) (φ : Formula 2)
    (he : ∀ z ∈ M, z ∈ family J ↔ φ.sat M (args x z)) :
    ∃ y ∈ N, ∃ ψ : Formula 2, ∀ w, family w ∈ M → ∀ A ∈ reals M,
      (∃ X ∈ reals M, Pseudo w X ∧ Cylinder J A X) ↔
        ψ.sat M (args y (ZFSet.pair (family w) (real A))) := by
  let P (v : Env 1) := ∃ u ∈ M, ∃ a ∈ M, ZFSet.pair u a = v 0 ∧ ReaderTest M x φ u a
  have d : Named M N P := by
    apply Named.someValue
    apply Named.someValue
    have u := (top M N 1).weaken
    have a := top M N 2
    exact ((u.pair a h).eq (top M N 0).weaken.weaken).and (reader_named h hb sub hx φ u a)
  obtain ⟨y,hy,ψ,hψ⟩ := pack_named h hb.empty (fun _ a _ b => ordered_mem hb a.2 b.2) d
  refine ⟨y,hy.2,ψ,fun w hw A ma => ?_⟩
  refine (reader_test_iff h φ he ma).trans (Iff.trans ?_ (hψ _ (ordered_mem h hw ma)))
  constructor
  · exact fun e => ⟨_,hw,_,ma,rfl,e⟩
  · rintro ⟨u,_,a,_,eq,e⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    exact e

end Idempotent_Ultrafilters.Universe
