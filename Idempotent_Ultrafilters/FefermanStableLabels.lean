module

public import Idempotent_Ultrafilters.FefermanLabelAllowed

/-! # A permitted reading table gives a name stable on the same band -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman

open ForcingName Collapse

variable {M : Set V} {G : Set (P rows)} {h : TransitiveZF M} {c : V}

theorem stableLabels (hg : (cohen h).GroundGeneric G) (hc : block c) (k : ℕ) :
    StableLabels h G c (labels h G c k) (agreement G c k) := by
  intro n X hx
  obtain ⟨t,mt,read⟩ := hx
  let S := cohen h
  let test (p i : V) := ZFSet.pair p i ∈ t ∧ Allowed c k n p
  have d : Definable M fun v : Env 2 => test (v 0) (v 1) :=
    ((Term.param mt).relation (first M 1) (first M 0).weaken h).and
      (allowed_def h (stage_mem h hc.1 hc.2) k (n := fun _ => n)
        (Term.param (nat_mem_model h n)) (first M 1))
  obtain ⟨R,mr,er⟩ := relation_set h S.inside h.infinity d
  obtain ⟨u,mu,eu⟩ := read_name h (rows_mem h) (rows_mem h) mr
  have stable (J) (hj : J.Nonempty) (eq : agreement G c k n J) :
      S.value J u = real X := by
    apply ZFSet.ext
    intro i
    rw [eu _ hj,mem_real_iff]
    constructor
    · rintro ⟨p,hp,_,mi,he⟩
      obtain ⟨_,_,_,_,⟨r,ok⟩,e⟩ := (er _).mp he
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      obtain ⟨j,rfl⟩ := mem_omega.mp mi
      exact ⟨j,(read j).mpr ⟨p,(eq _ ok).mp hp,r,ok⟩,rfl⟩
    · rintro ⟨j,mj,rfl⟩
      obtain ⟨p,hp,r,ok⟩ := (read j).mp mj
      exact ⟨p,(eq p ok).mpr hp,(Collapse.decode rows p).row,nat_mem_omega j,
        (er _).mpr ⟨_,S.point p,_,nat_mem_omega j,⟨r,ok⟩,rfl⟩⟩
  exact ⟨u,mu,stable G hg.1.inhabited (fun _ _ => Iff.rfl),
    fun J j _ eq => stable J j.generic.1.inhabited eq⟩

end Idempotent_Ultrafilters.Universe.Feferman
