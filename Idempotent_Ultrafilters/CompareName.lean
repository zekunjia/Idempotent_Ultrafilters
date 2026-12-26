module

public import Idempotent_Ultrafilters.UniformPersist

/-! # Persistence of a definable property of a real -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Site

variable {I : Type} [Preorder I] (S : Site M I) {F : Set I}

theorem persistent_real (h : TransitiveZF M) (hg : S.GroundGeneric F)
    (φ : Formula 3) {K x : V} (hk : K ∈ M) (hx : x ∈ M) {X : Set ℕ}
    (ha : X ∈ reals (S.ext F)) (ht : φ.sat (S.ext F) (Fin.cons (real X) (args K x))) :
    ∃ u ∈ M, S.value F u = real X ∧ ∃ p ∈ F, ∀ G, S.GroundGeneric G → p ∈ G →
      ∃ Y ∈ reals (S.ext G), S.value G u = real Y ∧
        φ.sat (S.ext G) (Fin.cons (real Y) (args K x)) := by
  obtain ⟨B,hb,eb⟩ := (S.standard_term h (first M 0)).image h h.infinity
  have cover : ∀ z ∈ real X, ∃ u ∈ B, S.value F u = z :=
    fun z e => ⟨_,(eb _).mpr ⟨z,real_subset_omega X e,rfl⟩,S.standard_value hg.1.inhabited z⟩
  obtain ⟨u,hu,sub,eu⟩ := S.name_below_table h hg hb ha cover
  let c (i : Fin 2) := S.standard (args K x i)
  have he : ∀ i, c i ∈ M := fun i => S.standard_mem h
    (Definable.cons_mem (v := fun _ : Fin 1 => K) hx (fun _ => hk) i)
  have truth {G : Set I} (hf : S.GroundGeneric G) :
      φ.sat (S.ext G) (Fin.cons (S.value G u) (args K x)) ↔
        ∃ q ∈ G, S.evaluate φ (Fin.cons u c) (S.code q) :=
    S.truth_cons (S.atoms h) hf.1 (S.meets h hf) φ he
      (fun i => S.standard_value hf.1.inhabited (args K x i)) hu
  rw [← eu] at ht
  obtain ⟨p,hp,force⟩ := (truth hg).mp ht
  refine ⟨u,hu,eu,p,hp,?_⟩
  intro G hf e
  have only : S.value G u ⊆ ZFSet.omega := by
    intro z hz
    obtain ⟨q,_,a,hqa,rfl⟩ := (S.mem_value _ _ _).mp hz
    obtain ⟨i,hi,rfl⟩ := (eb _).mp (ZFSet.pair_mem_prod.mp (sub hqa)).2
    rw [S.standard_value hf.1.inhabited]
    exact hi
  obtain ⟨Y,eq⟩ := subset_omega_iff.mp only
  exact ⟨Y,(S.mem_ext _ _).mpr ⟨u,hu,eq.symm⟩,eq.symm,eq ▸ (truth hf).mpr ⟨p,e,force⟩⟩

end Site

end Idempotent_Ultrafilters.Universe
