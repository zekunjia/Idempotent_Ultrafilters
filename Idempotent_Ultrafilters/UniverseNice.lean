module

public import Idempotent_Ultrafilters.UniverseExtension
public import Idempotent_Ultrafilters.UniverseRegular
public import Idempotent_Ultrafilters.UniverseCodeTable

/-! # Names for reals coded by arbitrary tables of conditions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

namespace Bits

variable {M : Set V} {G : Set (Reservoir M)}

noncomputable def name (M : Set V) (t : V) : Name (Reservoir M) :=
  ⟨Σ n : ℕ, {p : Reservoir M // ZFSet.pair (nat n) (real p.val) ∈ t},
    fun i => i.2.val,fun i => Name.ground _ (nat i.1)⟩

theorem val_name (t : V) (hg : G.Nonempty) :
    (name M t).val G = real (value t G) := by
  ext z
  rw [Name.mem_val,mem_real_iff]
  constructor
  · rintro ⟨⟨n,p,hp⟩,he,rfl⟩
    exact ⟨n,⟨p,he,hp⟩,(Name.val_ground hg _).symm⟩
  · rintro ⟨n,⟨p,hp,e⟩,rfl⟩
    exact ⟨⟨n,p,e⟩,hp,Name.val_ground hg _⟩

theorem hc_name (h : TransitiveZF M) (hm : M.Countable) (t : V) :
    (name M t).HC := by
  let : Countable (Reservoir M) := countable_reservoirs hm
  rw [name,Name.HC]
  exact ⟨inferInstance,fun i => Name.ground_hc h hm (nat_mem_model h i.1)⟩

theorem forces_name (h : TransitiveZF M) (hm : M.Countable)
    (t : V) (n : ℕ) (p : Reservoir M) :
    ((Name.ground _ (nat n)).membership (name M t)).forces p ↔ Regular M t n p.val := by
  let : Countable (Reservoir M) := countable_reservoirs hm
  have ha := Name.HC.membership_small
    (Name.ground_hc h hm (nat_mem_model h n)) (hc_name h hm t)
  let a := (Name.ground _ (nat n)).membership (name M t)
  have e (G : Set (Reservoir M)) (hg : IsFilter G) : a.holds G ↔ n ∈ value t G := by
    simp only [a,Name.holds_membership,Name.val_ground hg.inhabited,
      val_name t hg.inhabited,mem_real]
  rw [regular_iff M t n p]
  constructor
  · intro hp q hq
    obtain ⟨G,hg,hgq,hc⟩ := exists_filter q ha a.dense
    obtain ⟨b,hb,he⟩ := (e G hg).mp ((ha.forces_iff p).mp hp G hg (hg.upward hgq hq) hc)
    obtain ⟨r,_,h1,h2⟩ := hg.common hgq hb
    exact ⟨r,h1,b,h2,he⟩
  · intro hd
    apply a.regular p
    intro q hq
    obtain ⟨r,hr,b,hb,he⟩ := hd q hq
    exact ⟨r,hr,(ha.forces_iff r).mpr (fun G hg hp _ =>
      (e G hg).mpr ⟨b,hg.upward hp hb,he⟩)⟩

end Bits

end Idempotent_Ultrafilters.Universe
