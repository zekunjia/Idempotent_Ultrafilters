module

public import Idempotent_Ultrafilters.UniverseAbstract
public import Idempotent_Ultrafilters.RawGather

/-! # Tables for definable relations on stems and reservoirs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Pure

open ForcingName Set

def StemTest (M : Set V) (P : Set ℕ → Set ℕ → Prop) :=
  ∀ {k : ℕ} {s b : Env k → Set ℕ}, RealTerm M s → RealTerm M b →
    Definable M fun e => P (s e) (b e)

variable {M : Set V} {w : Mixed.Family}

theorem stem_table (h : TransitiveZF M) {P : Set ℕ → Set ℕ → Prop} (hp : StemTest M P) :
    ∃ T ∈ M, ∀ s ∈ reals M, ∀ B ∈ reals M,
      ZFSet.pair (real s) (real B) ∈ T ↔ P s B := by
  have hr : Definable M fun v : Env 2 => P (asReal (v 0)) (asReal (v 1)) :=
    hp ((first M 1).toReal h) ((first M 0).weaken.toReal h)
  obtain ⟨T,ht,ht'⟩ := relation_set h (reals_mem h) (reals_mem h)
    (R := fun x y => P (asReal x) (asReal y)) hr
  refine ⟨T,ht,fun s hs B hb => ?_⟩
  rw [ht']
  constructor
  · rintro ⟨x,_,y,_,he,e⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    simpa using he
  · exact fun e => ⟨_,mem_family.mpr hs,_,mem_family.mpr hb,by simpa using e,rfl⟩

def NumberTest (M : Set V) (P : ℕ → Set ℕ → Prop) :=
  ∀ {k : ℕ} {i : Env k → ℕ} {b : Env k → Set ℕ}, Number M i → RealTerm M b →
    Definable M fun e => P (i e) (b e)

theorem NumberTest.stem (h : TransitiveZF M) {P : ℕ → Set ℕ → Prop} (hp : NumberTest M P) :
    StemTest M (fun s b => ∀ i, s = {i} → P i b) := by
  intro k s b hs hb
  apply allNat h
  have hi := (first M k).num h
  have ht : RealTerm M (fun v : Env (k+1) => ({num (v 0)} : Set ℕ)) :=
    realAbstraction h (fun v j => j = num (v 0))
      ((((first M (k+1)).num h).eq hi.lift).congr fun _ _ => nat_inj.eq_iff)
  exact ((hs.weaken.eq ht).congr fun _ _ => real_inj.eq_iff).imp (hp hi hb.weaken)

theorem number_exists (hf : Mixed.FreeOn (reals M) w) {P : ℕ → Set ℕ → Prop}
    (he : ∀ i, ∃ B ∈ w, P i B) (s : Set ℕ) :
    ∃ B ∈ w, ∀ i, s = {i} → P i B := by
  by_cases hu : ∃ i, s = {i}
  · obtain ⟨i,rfl⟩ := hu
    obtain ⟨B,hB,hB'⟩ := he i
    exact ⟨B,hB,fun _ e => singleton_injective e ▸ hB'⟩
  · exact ⟨_,hf.univ,fun i e => False.elim (hu ⟨i,e⟩)⟩

end Idempotent_Ultrafilters.Universe.Pure
