module

public import Idempotent_Ultrafilters.RamseyReject
public import Idempotent_Ultrafilters.RamseyProject

/-!
# The contact alternative and density of projections

Failure of contact is witnessed by one omitted neighborhood in one
generic filter. Stabilizing that omission and intersecting with the
original centers gives a reservoir witnessing uniform rejection.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V}

theorem reject_or_contact (h : TransitiveZF M) {x : V} (hx : x ∈ M)
    {D : Set ℕ} (hd : D ∈ reals M)
    (hf : ∀ G, Generic G → D ∈ genericFamily G → Mixed.FreeOn (reals M) (readFamily h x G)) :
    Contacts h x D ∨ ∃ B ∈ reals M, Bad h x D B := by
  by_cases ht : Contacts h x D
  · exact Or.inl ht
  right
  unfold Contacts at ht
  push Not at ht
  obtain ⟨C,hc,cd,_,G,hg,hcg,hn⟩ := ht
  have d : RealTerm M (fun _ : Env 0 => D) := Term.param hd
  have c : RealTerm M (fun _ : Env 0 => C) := Term.param hc
  have y := reach_term h d c
  obtain ⟨p,hp,he⟩ := ((OpenTest.read h hx y).neg h).stabilize hg hn
  have hm := (hg.base h).inter hcg (show p.val ∈ genericFamily G from ⟨p,hp,rfl⟩)
  have hi : (C ∩ p.val).Infinite := by
    obtain ⟨q,_,eq⟩ := hm
    exact eq ▸ q.inf
  refine ⟨_,inter_mem_reals h hc p.mem,inter_subset_left.trans cd,hi,?_⟩
  intro H hh hb hmem
  have hu := hf H hh ((hh.base h).upward hb hd (inter_subset_left.trans cd))
  have hpH : p ∈ H := by
    obtain ⟨q,hq,eq⟩ := hb
    apply hh.1.upward hq
    apply Reservoir.of_subset
    rw [eq]
    exact inter_subset_right
  apply he H hh hpH
  apply hu.upward hmem (y.closed Fin.elim0 (fun i => Fin.elim0 i))
  rintro _ ⟨i,hi,hij⟩
  exact ⟨i,hi.1,hij⟩

theorem dense_of_contact (h : TransitiveZF M) (hc : DependentChoice M) {x : V} (hx : x ∈ M)
    (ht : ∀ D ∈ reals M, D.Infinite →
      (∀ G, Generic G → D ∈ genericFamily G → Mixed.FreeOn (reals M) (readFamily h x G)) →
      ∃ B ∈ reals M, B ⊆ D ∧ B.Infinite ∧ Contacts h x B)
    (p : Reservoir M) :
    ∃ q : Reservoir M, q ≤ p ∧ ∀ H, Generic H → q ∈ H →
      Mixed.FreeOn (reals M) (readFamily h x H) →
        ∃ g, MapCode M g ∧ (∀ i, {n | g n = i}.Finite) ∧
          Projection M (readFamily h x H) (genericFamily H) g := by
  by_cases he : ∃ G, Generic G ∧ p ∈ G ∧ Mixed.FreeOn (reals M) (readFamily h x G)
  · obtain ⟨G,hg,hp,hf⟩ := he
    obtain ⟨q,hq,hstable⟩ := (test_free h hc hx (k := 0)).stabilize hg hf
    obtain ⟨r,_,rp,rq⟩ := hg.1.common hp hq
    have hu : ∀ H, Generic H → r.val ∈ genericFamily H →
        Mixed.FreeOn (reals M) (readFamily h x H) := by
      rintro H hh ⟨s,hs,eq⟩
      apply hstable H hh
      have sr : s ≤ r := Reservoir.of_subset (subset_of_eq eq)
      exact hh.1.upward hs (sr.trans rq)
    obtain ⟨B,hb,br,bi,ct⟩ := ht r.val r.mem r.inf hu
    obtain ⟨A,ha,ab,ai,g,hg',fin,proj⟩ := contact_map h hc hb bi ct
    let a : Reservoir M := ⟨A,ha,ai⟩
    have ar : a ≤ r := Reservoir.of_subset (ab.trans br)
    exact ⟨a,ar.trans rp,fun H hh am f =>
      ⟨g,hg',fin,proj H hh ⟨a,am,rfl⟩ f⟩⟩
  · exact ⟨p,le_rfl,fun H hh hp hf => False.elim (he ⟨H,hh,hp,hf⟩)⟩

end Idempotent_Ultrafilters.Universe
