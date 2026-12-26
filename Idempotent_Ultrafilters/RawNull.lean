module

public import Idempotent_Ultrafilters.RawAdjoin

/-! # Ground coding of the universally omitted reals of a name

For a countable ground universe, every condition belongs to a generic
filter. The reals absent from every interpretation of a fixed name are
therefore exactly those for which no condition forces membership.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V}

def nullFamily (h : TransitiveZF M) (x : V) : Mixed.Family :=
  {A ∈ reals M | ∀ G : Set (Reservoir M), Generic G → real A ∉ (reservoirSite h).value G x}

theorem reservoir_member_iff (h : TransitiveZF M) {x : V} (hx : x ∈ M)
    {A : Set ℕ} (ha : A ∈ reals M) {G : Set (Reservoir M)} (hg : Generic G) :
    real A ∈ (reservoirSite h).value G x ↔ ∃ p ∈ G,
      (reservoirSite h).memberAt ((reservoirSite h).code p)
        ((reservoirSite h).standard (real A)) x := by
  let S := reservoirSite h
  have hstd := S.standard_mem h (mem_reals.mp ha)
  have ht := S.atomic_mem_truth hg.1 (S.meets h (hg.ground h)) hstd hx
  rw [S.standard_value hg.1.inhabited] at ht
  exact ht.trans (exists_congr fun p => and_congr_right fun _ =>
    (S.member_iff h hstd hx p).symm)

theorem null_iff (h : TransitiveZF M) (hm : M.Countable) {x : V} (hx : x ∈ M)
    {A : Set ℕ} (ha : A ∈ reals M) :
    A ∈ nullFamily h x ↔ ∀ c ∈ (reservoirSite h).carrier,
      ¬(reservoirSite h).memberAt c ((reservoirSite h).standard (real A)) x := by
  let S := reservoirSite h
  constructor
  · intro hn c hc
    obtain ⟨p,rfl⟩ := (S.elements c).mp hc
    obtain ⟨G,hg,hp⟩ := exists_generic hm p
    exact fun he => hn.2 G hg ((reservoir_member_iff h hx ha hg).mpr ⟨p,hp,he⟩)
  · intro hn
    refine ⟨ha,?_⟩
    intro G hg he
    obtain ⟨p,_,hf⟩ := (reservoir_member_iff h hx ha hg).mp he
    exact hn _ (S.point p) hf

theorem null_mem (h : TransitiveZF M) (hm : M.Countable) {x : V} (hx : x ∈ M) :
    family (nullFamily h x) ∈ M := by
  let S := reservoirSite h
  let P (A : Set ℕ) := ∀ c ∈ S.carrier, ¬S.memberAt c (S.standard (real A)) x
  have hd : Definable M (fun v : Env 1 => P (asReal (v 0))) := by
    unfold P
    apply Tower.ball h (Term.param S.inside)
    have hs := S.standard_term h ((first M 0).toReal h)
    exact (S.memberAt_def h (first M 1) hs.weaken (Term.param hx)).neg
  have e : nullFamily h x = {A ∈ reals M | P A} := by
    ext A
    exact ⟨fun hn => ⟨hn.1,(null_iff h hm hx hn.1).mp hn⟩,
      fun hp => (null_iff h hm hx hp.1).mpr hp.2⟩
  rw [e]
  exact byRule h P hd

theorem positive_condition (h : TransitiveZF M) (hm : M.Countable) {x : V} (hx : x ∈ M)
    {A : Set ℕ} (ha : A ∈ reals M) (hp : A ∉ nullFamily h x) :
    ∃ p : Reservoir M, ∀ G, Generic G → p ∈ G → real A ∈ (reservoirSite h).value G x := by
  rw [null_iff h hm hx ha] at hp
  push Not at hp
  obtain ⟨c,hc,he⟩ := hp
  obtain ⟨p,rfl⟩ := ((reservoirSite h).elements c).mp hc
  exact ⟨p,fun G hg hpg => (reservoir_member_iff h hx ha hg).mpr ⟨p,hpg,he⟩⟩

end Idempotent_Ultrafilters.Universe
