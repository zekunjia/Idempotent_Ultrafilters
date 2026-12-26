module

public import Idempotent_Ultrafilters.StrongBound

/-! # Regularity for arbitrary small domains -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

variable {K X Y a b : V}

theorem StrongLimit.larger (e : StrongLimit M K) (h : TransitiveZF M) (ha : a ∈ K) :
    ∃ b ∈ K, a ∈ b := by
  have co : Endomap M (fun _ => a) := fun _ => Term.param (h.transitive e.mem ha)
  obtain ⟨f,hf,hu,hg⟩ := co.graph h h.infinity
  obtain ⟨b,hb,he⟩ := e.regular _ e.infinite _ hf hu
  exact ⟨b,hb,he _ (nat_mem_omega 0) a ha (hg _ (nat_mem_omega 0))⟩

theorem StrongLimit.bound (e : StrongLimit M K) (h : TransitiveZF M)
    (_hx : X ∈ M) (hs : BelowSize M K X) {f : V} (hf : f ∈ M) (hu : Functional f) :
    ∃ b ∈ K, ∀ i ∈ X, ∀ j ∈ K, ZFSet.pair i j ∈ f → j ∈ b := by
  obtain ⟨a,ha,g,hg,hv,ht⟩ := hs
  have comp : Endomap M (fun u => applyGraph f (applyGraph g u)) :=
    fun t => (Term.param hf).app ((Term.param hg).app t h (fun _ _ => hv)) h (fun _ _ => hu)
  obtain ⟨r,hr,hr',p⟩ := comp.graph h (h.transitive e.mem ha)
  obtain ⟨b,hb,q⟩ := e.regular _ ha _ hr hr'
  refine ⟨b,hb,fun i hi j hj ij => ?_⟩
  obtain ⟨n,hn,en⟩ := ht i hi
  have hit := p n hn
  rw [hv.apply_eq en,hu.apply_eq ij] at hit
  exact q _ hn j hj hit

end Idempotent_Ultrafilters.Universe
