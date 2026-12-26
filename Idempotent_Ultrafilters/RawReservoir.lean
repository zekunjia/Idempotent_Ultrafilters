module

public import Idempotent_Ultrafilters.RawSite
public import Idempotent_Ultrafilters.UniverseGeneric

/-! # The ground site of infinite reservoirs ordered by almost inclusion -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V}

noncomputable def reservoirSite (h : TransitiveZF M) : Site M (Reservoir M) where
  carrier := family {A ∈ reals M | A.Infinite}
  code p := real p.val
  inj := by
    rintro ⟨A,ha,hi⟩ ⟨B,hb,hj⟩ e
    have eq : A = B := real_inj e
    subst B
    rfl
  inside := byRule h Set.Infinite (infinite_def h ((first M 0).toReal h))
  elements z := by
    rw [mem_family_iff]
    exact ⟨fun ⟨A,⟨ha,hi⟩,e⟩ => ⟨⟨A,ha,hi⟩,e⟩,fun ⟨p,e⟩ => ⟨p.val,⟨p.mem,p.inf⟩,e⟩⟩
  refines x y := (asReal x \ asReal y).Finite
  law p q := by
    rw [asReal_real,asReal_real]
    rfl
  test := fun hf hg => almost_def h (hf.toReal h) (hg.toReal h)

theorem reservoirGeneric_code (h : TransitiveZF M) {k : ℕ} {x : Env k → V} (hx : Term M x) :
    Definable M fun v => ∃ p : Reservoir M, real p.val = x v :=
  (hx.mem (Term.param (reservoirSite h).inside)).congr fun _ _ =>
    (reservoirSite h).elements _

theorem generic_over (h : TransitiveZF M) {G : Set (Reservoir M)} (hg : ForcingName.IsFilter G)
    (hm : ∀ D ∈ M, ForcingName.Dense {p : Reservoir M | real p.val ∈ D} →
      ∃ p ∈ G, real p.val ∈ D) : Generic G := by
  refine ⟨hg,?_⟩
  rintro _ ⟨hd,D,hD,rfl⟩
  exact show ∃ p ∈ G, (reservoirSite h).code p ∈ D from hm D hD hd

end Idempotent_Ultrafilters.Universe
