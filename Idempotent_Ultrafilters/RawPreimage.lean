module

public import Idempotent_Ultrafilters.RawOpenQuant
public import Idempotent_Ultrafilters.RawPush

/-! # Pulling a ground test back along an internal injection -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

open Set

variable {k : ℕ} {f : ℕ → ℕ} {a : Env k → Set ℕ}

theorem OpenTest.filter (ha : RealTerm M a) :
    OpenTest M (fun v G => a v ∈ genericFamily G) := by
  refine ⟨fun v z => z = real (a v),(first M k).eq ha.weaken,?_⟩
  intro v _ G _
  exact ⟨fun ⟨p,hp,he⟩ => ⟨p,hp,congrArg real he⟩,
    fun ⟨p,hp,he⟩ => ⟨p,hp,real_inj he⟩⟩

theorem OpenTest.premap {T : Test M k} (ht : OpenTest M T)
    (h : TransitiveZF M) (hf : omegaGraph (fun i => nat (f i)) ∈ M)
    (hpush : ∀ G : Set (Reservoir M), Generic G → Generic (pushed f G)) :
    OpenTest M (fun v G => T v (pushed f G)) := by
  obtain ⟨F,hd,he⟩ := ht
  let Q := fun (v : Env k) (z : V) (G : Set (Reservoir M)) =>
    (asReal z).Infinite ∧ F v z ∧ f ⁻¹' asReal z ∈ genericFamily G
  have ho : OpenTest M (fun v G => ∃ z ∈ family (reals M), Q v z G) := by
    apply OpenTest.bounded h (reals_mem h) Q
    have a := (first M k).toReal h
    have d := (infinite_def h a)
    exact (OpenTest.const d).and ((OpenTest.const hd).and
      (OpenTest.filter (preimage_term h hf a)) h) h
  apply ho.congr
  intro v hv G hg
  rw [he v hv _ (hpush G hg)]
  unfold Q
  constructor
  · rintro ⟨z,hz,hi,hr,hp⟩
    obtain ⟨A,ha,rfl⟩ := mem_family_iff.mp hz
    rw [asReal_real] at hi hp
    exact ⟨⟨A,ha,hi⟩,hp,hr⟩
  · rintro ⟨p,hp,hr⟩
    refine ⟨_,mem_family.mpr p.mem,?_⟩
    rw [asReal_real]
    exact ⟨p.inf,hr,hp⟩

end Idempotent_Ultrafilters.Universe
