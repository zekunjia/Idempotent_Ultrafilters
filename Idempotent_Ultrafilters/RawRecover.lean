module

public import Idempotent_Ultrafilters.RawCompressed
public import Idempotent_Ultrafilters.UniverseBlocks

/-! # Local finite-fiber recovery for families in an extension -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

open Set Binary

def RecoversAll (h : TransitiveZF M) (G : Set (Reservoir M)) : Prop :=
  ∀ U, family U ∈ (reservoirSite h).ext G → Mixed.FreeOn (reals M) U →
    ∃ a, MapCode M a ∧ (∀ i, {n | a n = i}.Finite) ∧ Projection M U (genericFamily G) a

variable {x : V} {G : Set (Reservoir M)} {a b : ℕ → ℕ}

theorem projected_mem (h : TransitiveZF M) (hx : x ∈ M) (hg : Generic G)
    (ha : MapCode M a) :
    family (pushFamily M a (readFamily h x G)) ∈ (reservoirSite h).ext G := by
  have ht := OpenTest.read h hx (preimage_term h ha ((first M 0).toReal h))
  obtain ⟨y,hy,he⟩ := represent h (Q := fun C H => a ⁻¹' C ∈ readFamily h x H) ht
  exact ((reservoirSite h).mem_ext G _).mpr ⟨_,hy,he G hg⟩

theorem recover_condition (h : TransitiveZF M) (hx : x ∈ M) (hg : Generic G)
    (ha : MapCode M a) (hb : MapCode M b)
    (hp : Projection M (pushFamily M a (readFamily h x G)) (genericFamily G) b) :
    ∃ p ∈ G, ∀ H, Generic H → p ∈ H →
      Projection M (readFamily h x H) (genericFamily H) (b ∘ a) := by
  have ht : OpenTest M (fun _ : Env 0 => fun H =>
      Projection M (readFamily h x H) (genericFamily H) (b ∘ a)) := by
    unfold Projection
    apply OpenTest.allReal h
    have C := (first M 0).toReal h
    exact (OpenTest.read h hx (preimage_term h ha (preimage_term h hb C))).iff
      (OpenTest.filter C) h
  apply ht.stabilize hg
  intro C hc
  exact (and_iff_right (preimage_real h hb hc)).symm.trans (hp C hc)

theorem normalize (h : TransitiveZF M) (hc : DependentChoice M) (hx : x ∈ M)
    (ha : MapCode M a) (hb : MapCode M b)
    (fa : ∀ i, {n | a n = i}.Finite) (fb : ∀ i, {n | b n = i}.Finite)
    (p : Reservoir M) (hr : ∀ H, Generic H → p ∈ H → GoodAt h x H ∧
      Projection M (readFamily h x H) (genericFamily H) (a ∘ low) ∧
      Projection M (readFamily h x H) (genericFamily H) (b ∘ high)) :
    ∃ y, EndpointName h y := by
  obtain ⟨f,k,hf,hk,hfi,hs,hkm,ea,eb⟩ := thin_fibers h hc ha hb fa fb p
  have hi := hfi.injective
  have ht := squeeze_mem h hk
  obtain ⟨y,hy,he⟩ := push_name h hx hf hi ht
  have step (H : Set (Reservoir M)) (hh : Generic H) :=
    hr _ (push_generic h hf hi hh) (pushed_contains h hh hs)
  have l (H) (hh : Generic H) := align h (step H hh).1.1 hh hf hi (low_mem h) ha
    (low_mem h) ht ea (fun _ => squeeze_low hkm) (step H hh).2.1
  have r (H) (hh : Generic H) := align h (step H hh).1.1 hh hf hi (high_mem h) hb
    (high_mem h) ht eb (fun _ => squeeze_high hkm) (step H hh).2.2
  refine ⟨y,hy,?_,?_,?_,?_⟩
  · intro H hh
    rw [he H hh]
    exact squeeze_free h (step H hh).1.1 hk hh (l H hh)
  · intro H hh
    obtain ⟨hu,hi'⟩ := (step H hh).1
    rw [he H hh]
    apply push_idem h hu hi' ht _ (squeeze_law h hu hkm hh (l H hh))
    rw [← he H hh]
    exact fun _ => readTrace_mem h hc hy hh
  · intro H hh
    rw [he H hh]
    exact push_project h low (low_mem h) (l H hh)
  · intro H hh
    rw [he H hh]
    exact push_project h high (high_mem h) (r H hh)

end Idempotent_Ultrafilters.Universe
