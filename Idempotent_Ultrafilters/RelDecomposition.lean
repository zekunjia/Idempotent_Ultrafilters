module

public import Idempotent_Ultrafilters.RelSimulation

/-! # Reduction of internal generation to a nonconstant decomposition -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r u v q : Mixed.Family} {f g : ℕ → Mixed.Family}

def Decomposes (M : Set V) (p r : Mixed.Family) : Prop :=
  ∃ f, Seq M f ∧ (∀ i, IsUF M (f i)) ∧ Limits M p r f ∧
    {i | f i ≠ r ∧ Computed M p (f i)} ∈ p

theorem generated_of_decomposition (h : TransitiveZF M) (hc : InternalChoice M)
    (hp : SelectiveOn M p) (wp : family p ∈ M)
    (dec : ∀ u, Computed M p u → Mixed.FreeOn (reals M) u → Decomposes M p u)
    (hu : Computed M p u) (iu : IsUF M u) : Generated M p u := by
  let K := {v | Computed M p v ∧ IsUF M v ∧ ¬ Generated M p v}
  have ip := of_free wp hp.1
  have free (v) (hv : v ∈ K) : Mixed.FreeOn (reals M) v := by
    by_contra hn
    obtain ⟨n,e⟩ := hv.2.1.of_not_free hn
    exact hv.2.2 (e.symm ▸ Generated.principal n)
  have sp (v) (hv : v ∈ K) : Splits M p K v := by
    obtain ⟨f,hf,uf,lf,hd⟩ := dec v hv.1 (free _ hv)
    have ne : {i | f i ≠ v} ∈ p := ip.upward hd (hf.ne_const h hv.2.1) (fun _ e => e.1)
    obtain ⟨D,H,ds,hh,de,pair⟩ := Limits.disjoint h hc hp wp hv.2.1 hf uf lf ne
    have ng := (ip.compl_iff (hf.gen_mem h wp)).mpr fun hg =>
      hv.2.2 (Generated.of_large h hp.1 hv.2.1 hf lf hg)
    exact ⟨f,hf,uf,lf,D,_,ip.inter hh (ip.inter hd ng),ds,
      fun i hi => ⟨⟨hi.2.1.2,uf i,hi.2.2⟩,de i hi.1⟩,pair.mono inter_subset_left⟩
  exact by_contra fun hn =>
    no_simulation h (hc.dependentChoice h) ip free sp hu ⟨hu,iu,hn⟩

end Idempotent_Ultrafilters.Universe.Rel
