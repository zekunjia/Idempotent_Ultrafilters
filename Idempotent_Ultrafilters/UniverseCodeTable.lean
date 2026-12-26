module

public import Idempotent_Ultrafilters.UniverseFusion

/-! # Coding a definable number–real relation by an internal table -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V}

theorem encodeTable (h : TransitiveZF M) (P : ℕ → Set ℕ → Prop)
    (hp : Definable M (fun v : Env 2 => P (num (v 0)) (asReal (v 1)))) :
    ∃ t ∈ M, ∀ n, ∀ A ∈ reals M, ZFSet.pair (nat n) (real A) ∈ t ↔ P n A := by
  obtain ⟨Z,hz,hbound⟩ := Fusion.bound h h.infinity (reals_mem h)
  have hd : Definable M (fun v : Env 1 => ∃ X ∈ reals M, ∃ i : ℕ,
      v 0 = ZFSet.pair (nat i) (real X) ∧ P i X) := by
    apply exReal h
    apply exNat h
    have hi := (first M 2).num h
    have hx := (first M 1).weaken.toReal h
    exact ((first M 0).weaken.weaken.eq (hi.pair hx h)).and
      (hp.reindex (Fin.castAdd 1))
  obtain ⟨t,ht,he⟩ := hd.separate h hz
  refine ⟨t,ht,fun n A ha => ?_⟩
  rw [he,and_iff_right (hbound _ (nat_mem_omega n) _ (mem_family.mpr ha))]
  simp only [ZFSet.pair_inj,nat_inj.eq_iff,real_inj.eq_iff]
  constructor
  · rintro ⟨X,_,i,⟨rfl,rfl⟩,hp'⟩
    exact hp'
  · exact fun e => ⟨A,ha,n,⟨rfl,rfl⟩,e⟩

end Idempotent_Ultrafilters.Universe
