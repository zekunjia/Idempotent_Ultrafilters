module

public import Idempotent_Ultrafilters.UniverseSelective
public import Idempotent_Ultrafilters.UniverseDiagonal
public import Idempotent_Ultrafilters.UniverseFusion

/-! # The generic family is new; internal descending chains have lower bounds -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {G : Set (Reservoir M)}

theorem Generic.new (hg : Generic G) (h : TransitiveZF M) :
    family (genericFamily G) ∉ M := by
  intro hm
  have hu := hg.free h
  have hd (p : Reservoir M) : ∃ q ≤ p, q.val ∉ genericFamily G := by
    obtain ⟨B,hb,hs,hi,hj⟩ := internal_split h p.mem p.inf
    by_cases e : B ∈ genericFamily G
    · have hm' : p.val \ B ∈ reals M := inter_mem_reals h p.mem (compl_mem_reals h hb)
      refine ⟨⟨_,hm',hj⟩,Reservoir.of_subset sdiff_subset,fun f => ?_⟩
      exact (hu.compl_iff hb).mpr e (hu.upward f (compl_mem_reals h hb) (fun _ hx => hx.2))
    exact ⟨⟨B,hb,hi⟩,Reservoir.of_subset hs,e⟩
  obtain ⟨p,hp,e⟩ := hg.hit h (fun A => A ∉ genericFamily G)
    ((((first M 0).toReal h).mem (Term.param hm)).congr fun _ _ => mem_family).neg hd
  exact e ⟨p,hp,rfl⟩

theorem Reservoir.bound (h : TransitiveZF M) {s : ℕ → Reservoir M}
    (hs : omegaGraph (fun i => real (s i).val) ∈ M) (hd : ∀ n, s (n+1) ≤ s n) :
    ∃ p, ∀ i, p ≤ s i := by
  obtain ⟨B,hb,hi,he⟩ := diagonal h hs (fun n => (s n).inf) hd
  exact ⟨⟨B,hb,hi⟩,he⟩

end Idempotent_Ultrafilters.Universe
