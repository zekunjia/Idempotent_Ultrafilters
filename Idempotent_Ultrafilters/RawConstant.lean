module

public import Idempotent_Ultrafilters.RawName
public import Idempotent_Ultrafilters.RawGround
public import Idempotent_Ultrafilters.UniverseTransitive

/-!
# Evaluating the ground names and the canonical filter name

Every child of a constant name appears at every condition, so its
evaluation requires only that the evaluating set is nonempty. The
canonical filter name uses the ground code of each condition as its
label and the corresponding constant name as its target.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)

theorem standard_value {G : Set P} (hg : G.Nonempty) (x : V) :
    S.value G (S.standard x) = x := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
    apply ZFSet.ext
    intro z
    rw [mem_value]
    constructor
    · rintro ⟨p,_,y,hy,rfl⟩
      obtain ⟨q,u,hu,e⟩ := (S.mem_standard _ _).mp hy
      rw [← (ZFSet.pair_inj.mp e).2,ih u hu]
      exact hu
    · intro hz
      obtain ⟨p,hp⟩ := hg
      exact ⟨p,hp,_,(S.mem_standard _ _).mpr ⟨p,z,hz,rfl⟩,ih z hz⟩

theorem includes (h : TransitiveZF M) {G : Set P} (hg : IsFilter G) : M ⊆ S.ext G :=
  fun x hx => (S.mem_ext G x).mpr ⟨_,S.standard_mem h hx,S.standard_value hg.inhabited x⟩

theorem generic_mem (h : TransitiveZF M) {G : Set P} (hg : IsFilter G) :
    ZFSet.range (fun p : G => S.code p.val) ∈ S.ext G := by
  obtain ⟨C,hC,he⟩ := (S.standard_term h (first M 0)).graph_mem h S.inside
  refine (S.mem_ext G _).mpr ⟨C,hC,?_⟩
  apply ZFSet.ext
  intro z
  rw [mem_value,ZFSet.mem_range]
  constructor
  · rintro ⟨p,hp,y,hy,rfl⟩
    obtain ⟨a,_,e⟩ := (he _).mp hy
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    exact ⟨⟨p,hp⟩,(S.standard_value hg.inhabited _).symm⟩
  · rintro ⟨p,rfl⟩
    exact ⟨_,p.property,_,(he _).mpr ⟨_,S.point p.val,rfl⟩,S.standard_value hg.inhabited _⟩

end Idempotent_Ultrafilters.Universe.Site
