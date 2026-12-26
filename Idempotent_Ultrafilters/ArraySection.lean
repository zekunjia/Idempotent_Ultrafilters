module

public import Idempotent_Ultrafilters.ArrayName
public import Idempotent_Ultrafilters.IdealDecide

/-! # Sections of finite words agree with additive translates -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {K : V}

open Words

namespace Arrays

variable {R : Words.Family} {G : Set (Reservoir M)} {A B D : Set ℕ}

theorem section_mask (A : Set ℕ) (s : Word) :
    sec (mask A) s = mask (blockSection A (encode s)) := by
  ext t
  change (hi s < lo t ∧ encode (glue s t) ∈ A) ↔
    (Binary.high (encode s) < Binary.low (encode t) ∧ encode t + encode s ∈ A)
  rw [high_encode,low_encode]
  exact and_congr_right fun u => by rw [encode_glue u,Nat.add_comm]

theorem Ready.section_vote (a : Ready R G) (h : TransitiveZF M) (c : Coherent R)
    (g : Generic G) (ha : A ∈ reals M) (s : Word) :
    vote R G (sec (mask A) s) ↔ shift A (encode s) ∈ output R G := by
  have b := block_real h ha (encode s)
  have f := shift_mem h ha (encode s)
  obtain ⟨t,l,p,q,_⟩ := a.realize h c g b f ha (hi s + 1)
  rw [section_mask,← q]
  have e : encode t ∈ blockSection A (encode s) ↔ vote R G (mask (blockSection A (encode s))) :=
    p.trans (and_iff_right b)
  rw [← e]
  exact and_iff_right (by rw [high_encode,low_encode]; exact l)

theorem Ready.idempotent (a : Ready R G) (h : TransitiveZF M) (dc : DependentChoice M)
    (c : Coherent R) (g : Generic G) (d : Recorded M R) :
    Mixed.IdempotentOn (reals M) (output R G) := by
  intro X hx
  have t := d.trace h dc g hx
  obtain ⟨I,S,r,y,⟨i,hi⟩,_⟩ := a.sample hx hx hx
  have z := S.read_sharp i (vote R G) (fun j => bit h c g r y j (.inl rfl))
  rw [hi] at z
  have eq : S.sharp i = mask (traceOf (output R G) X) := by
    rw [z]
    exact Set.ext (a.section_vote h c g hx)
  change (X ∈ reals M ∧ vote R G (mask X)) ↔
    traceOf (output R G) X ∈ reals M ∧ vote R G (mask (traceOf (output R G) X))
  rw [and_iff_right hx,and_iff_right t,bit h c g r y i (.inl hi.symm),
    bit h c g r y i (.inr eq.symm)]

end Arrays

end Idempotent_Ultrafilters.Universe
