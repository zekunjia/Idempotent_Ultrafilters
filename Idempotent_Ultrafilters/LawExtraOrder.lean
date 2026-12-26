module

public import Idempotent_Ultrafilters.LawExtraTriple

/-! # Why the order of the mask, reservoir and coupling quantifiers matters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Law.Orbit

open Filter MeasureTheory Set Words
open scoped Classical

/-- At a singleton probe, translating by a mask determines whether the two
answer bits must be equal on any reservoir on which this mask is constant. -/
theorem probe_bits {C : Listing} {i : ℕ} (hi : C.term i = probe 0)
    {A : Mask} {X : Set ℕ} {z : Triple}
    (h : JointFinite C.tests X (first z) (second A z)) :
    ∃ n ∈ X, (z.2.1 i ^^ bits A (singletonWord n)) = z.2.2 i := by
  obtain ⟨n,hn,he⟩ := (h {i}).nonempty
  obtain ⟨ha,hb⟩ := he i (Finset.mem_singleton_self i)
  simp only [Listing.tests,hi,probe,Term.test,Nat.add_zero,first,second] at ha hb
  exact ⟨n,hn,by rw [← ha,hb]⟩

/-- Even if the joint law is arbitrary and no marginal constraint is imposed,
it cannot in general be fixed after the mask but before the subreservoir. -/
theorem cannot_fix_couplings {C : Listing} {i : ℕ} (hi : C.term i = probe 0)
    {D : Set ℕ} (hd : D.Infinite) :
    ∃ A : Mask, ∀ π : ProbabilityMeasure Triple,
      ¬ ∀ X ⊆ D, X.Infinite → Meets C A π X := by
  let f (n : ℕ) := (hd.natEmbedding _ n).val
  have hinj : Function.Injective f :=
    fun _ _ h => (hd.natEmbedding _).injective (Subtype.ext h)
  let U := range fun n => f (2*n)
  let V := range fun n => f (2*n+1)
  have ui : U.Infinite := infinite_range_of_injective fun a b h => by
    have : 2*a = 2*b := hinj h
    omega
  have vi : V.Infinite := infinite_range_of_injective fun a b h => by
    have : 2*a+1 = 2*b+1 := hinj h
    omega
  have us : U ⊆ D := by rintro _ ⟨n,rfl⟩; exact (hd.natEmbedding _ _).property
  have vs : V ⊆ D := by rintro _ ⟨n,rfl⟩; exact (hd.natEmbedding _ _).property
  let A := singletonWord '' U
  refine ⟨A,fun π h => ?_⟩
  have : IsProbabilityMeasure π.toMeasure := π.property
  have hu := h U us ui
  have hv := h V vs vi
  unfold Meets at hu hv
  obtain ⟨z,z₁,z₂⟩ := (hu.and hv).exists
  obtain ⟨n,hn,e⟩ := probe_bits hi z₁
  obtain ⟨m,hm,d⟩ := probe_bits hi z₂
  have yes : singletonWord n ∈ A := mem_image_of_mem _ hn
  have no : singletonWord m ∉ A := by
    rintro ⟨k,hk,eq⟩
    have km := singletonWord_inj eq
    obtain ⟨a,rfl⟩ := hk
    obtain ⟨b,rfl⟩ := hm
    have : 2*a = 2*b+1 := hinj km
    omega
  rw [← d] at e
  cases hh : z.2.1 i <;> simp [bits,yes,no,hh] at e

theorem probes_split {D : Set ℕ} (hd : D.Infinite) :
    ∃ A : Mask, ∀ π : ProbabilityMeasure Triple,
      ¬ ∀ X ⊆ D, X.Infinite → Meets probes A π X :=
  cannot_fix_couplings (i := 0) rfl hd

end Idempotent_Ultrafilters.Law.Orbit
