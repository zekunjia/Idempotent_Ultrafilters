module

public import Idempotent_Ultrafilters.RawIdeal

/-!
# Return decisions modulo an internal endpoint ideal

Apply recurrence to the part of the original set outside the return
decision. Its recurrent section is positive even after intersection
with this part, so the section already lies over the required endpoint.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Binary

variable {M : Set V} {J : Mixed.Family}

theorem EndpointIdeal.returns (hj : EndpointIdeal M J) (h : TransitiveZF M)
    {A C : Set ℕ} (ha : A ∈ reals M) (hc : C ∈ reals M)
    (hp : (high ⁻¹' C) \ A ∈ J)
    (hd : ∀ s : ℕ, (high ⁻¹' C) \ blockSection A s ∈ J ∨
      (high ⁻¹' C) ∩ blockSection A s ∈ J)
    {B : Set ℕ} (hb : B ∈ reals M)
    (e : ∀ s : ℕ, s ∈ B ↔ (high ⁻¹' C) \ blockSection A s ∈ J) :
    (high ⁻¹' C) \ B ∈ J := by
  let D := ((high ⁻¹' C) \ B) ∩ A
  have hr := diff_real h (preimage_real h (high_mem h) hc) hb
  by_contra hn
  have hs : D ∉ J := by
    intro hD
    apply hn
    apply hj.downward _ hr _ (hj.union _ hD _ hp)
    intro s hmem
    by_cases hsa : s ∈ A
    · exact Or.inl ⟨hmem,hsa⟩
    · exact Or.inr ⟨hmem.1,hsa⟩
  obtain ⟨s,hs',_,hsec,hpos⟩ := hj.step _ (inter_mem_reals h hr ha) hs
  have hneg := (hd s).resolve_left fun hbad => hs'.1.2 ((e s).mpr hbad)
  apply hpos
  apply hj.downward _ hsec _ hneg
  exact fun _ ht => ⟨ht.1.1.1,ht.2.1,ht.2.2.2⟩

end Idempotent_Ultrafilters.Universe
