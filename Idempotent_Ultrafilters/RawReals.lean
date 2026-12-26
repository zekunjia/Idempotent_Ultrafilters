module

public import Idempotent_Ultrafilters.RawFilter
public import Idempotent_Ultrafilters.RawFormula
public import Idempotent_Ultrafilters.RawPower
public import Idempotent_Ultrafilters.UniverseBits
public import Idempotent_Ultrafilters.UniverseCodeTable

/-!
# Preservation of the reals by the reservoir extension

The atomic test for membership of a constant number in a fixed raw
name defines a single ground table. Its filter interpretation reads the
numerical part of the value of that name. Dependent choice in the
ground domain permits simultaneous decision of that table.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V}

/-- The table works for all filters satisfying the catalogue, even
when the name has non-numerical members as well. -/
theorem reservoir_table (h : TransitiveZF M) (hat : (reservoirSite h).Atoms)
    {a : V} (ha : a ∈ M) :
    ∃ t ∈ M, ∀ G : Set (Reservoir M), IsFilter G →
      Meets G (Formula.catalogue (reservoirSite h).names) →
      ∀ n, nat n ∈ (reservoirSite h).value G a ↔ n ∈ Bits.value t G := by
  let S := reservoirSite h
  let R (n : ℕ) (A : Set ℕ) := S.memberAt (real A) (S.standard (nat n)) a
  have hd : Definable M (fun v : Env 2 => R (num (v 0)) (asReal (v 1))) :=
    S.memberAt_def h ((Term.var M (1 : Fin 2)).toReal h)
      (S.standard_term h ((first M 1).num h)) (Term.param ha)
  obtain ⟨t,ht,he⟩ := encodeTable h R hd
  refine ⟨t,ht,fun G hg hm n => ?_⟩
  have hn := S.standard_mem h (nat_mem_model h n)
  have ha' := S.atomic_mem_truth hg hm hn ha
  rw [S.standard_value hg.inhabited] at ha'
  exact ha'.trans (exists_congr fun p => and_congr_right fun _ =>
    ((he n _ p.mem).trans (hat.mem p _ hn _ ha)).symm)

theorem reservoir_reals (h : TransitiveZF M) (hc : DependentChoice M)
    {G : Set (Reservoir M)} (hat : (reservoirSite h).Atoms) (hg : Generic G)
    (hm : Meets G (Formula.catalogue (reservoirSite h).names)) :
    reals M = reals ((reservoirSite h).ext G) := by
  refine Set.Subset.antisymm (fun _ ha => (reservoirSite h).includes h hg.1 ha) ?_
  intro A ha
  obtain ⟨a,ha',e⟩ := ((reservoirSite h).mem_ext G _).mp (mem_reals.mp ha)
  obtain ⟨t,ht,he⟩ := reservoir_table h hat ha'
  have eq : A = Bits.value t G := by
    ext n
    rw [← mem_real,← e,he G hg.1 hm]
  rw [eq]
  exact Bits.no_new h hc hg ht

end Idempotent_Ultrafilters.Universe
