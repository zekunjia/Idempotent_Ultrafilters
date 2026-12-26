module

public import Idempotent_Ultrafilters.RawQuotientHit

/-!
# Factoring an extension through an intermediate generic

If the labels of a second generic are in the first extension, the first
generic is still generic for a restricted order over the second extension.
Its labels are unchanged, so the resulting extension is the original one
by minimality. The argument does not require external countability.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P Q : Type} [Preorder P] [Preorder Q]
  (S : Site M P) (T : Site M Q)
  {G : Set P} {H : Set Q} {x : V}

theorem quotient_labels (h : TransitiveZF M) (hg : S.GroundGeneric G) (hh : T.GroundGeneric H)
    (hx : x ∈ M) (he : S.value G x = T.labels H) :
    (S.quotient T h hh hx).labels (Subtype.val ⁻¹' G) = S.labels G := by
  have sub := S.subset_residue T h hg hx he
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨⟨p,hp⟩,rfl⟩ := ZFSet.mem_range.mp hz
    exact S.code_mem_labels (show p.val ∈ G from hp)
  · intro hz
    obtain ⟨⟨p,hp⟩,rfl⟩ := ZFSet.mem_range.mp hz
    exact (S.quotient T h hh hx).code_mem_labels
      (show (⟨p,sub hp⟩ : S.residue T x H) ∈ Subtype.val ⁻¹' G from hp)

theorem quotient_ext (h : TransitiveZF M) (hg : S.GroundGeneric G) (hh : T.GroundGeneric H)
    (hx : x ∈ M) (he : S.value G x = T.labels H) :
    (S.quotient T h hh hx).ext (Subtype.val ⁻¹' G) = S.ext G := by
  let U := S.quotient T h hh hx
  have hn := T.generic_extension h hh
  have hL := S.generic_extension h hg
  have hs := S.includes h hg.1
  have hu := S.quotient_generic T h hg hh hx he
  have eq : U.labels (Subtype.val ⁻¹' G) = S.labels G := S.quotient_labels T h hg hh hx he
  have hm : T.labels H ∈ S.ext G := (S.mem_ext _ _).mpr ⟨x,hx,he⟩
  apply Set.Subset.antisymm
  · apply U.minimal hn hL (T.minimal h hL hs hm)
    change U.labels (Subtype.val ⁻¹' G) ∈ S.ext G
    rw [eq]
    exact S.generic_mem h hg.1
  · have sub := (T.includes h hh.1).trans (U.includes hn hu.1)
    apply S.minimal h (U.generic_extension hn hu) sub
    change S.labels G ∈ U.ext (Subtype.val ⁻¹' G)
    rw [← eq]
    exact U.generic_mem hn hu.1

/-- The restricted poset has exactly the original comparison on its
surviving conditions and exactly the original coding. In particular its
carrier is a subset of the original carrier. -/
theorem factor (h : TransitiveZF M) (hg : S.GroundGeneric G) (hh : T.GroundGeneric H)
    (hm : T.labels H ∈ S.ext G) :
    ∃ C : Set P, ∃ U : Site (T.ext H) C,
      U.carrier ⊆ S.carrier ∧ (∀ p : C, U.code p = S.code p.val) ∧
      G ⊆ C ∧ U.GroundGeneric (Subtype.val ⁻¹' G) ∧
      U.ext (Subtype.val ⁻¹' G) = S.ext G := by
  obtain ⟨x,hx,he⟩ := (S.mem_ext _ _).mp hm
  exact ⟨_,S.quotient T h hh hx,S.quotient_sub T h hh hx,fun _ => rfl,
    S.subset_residue T h hg hx he,S.quotient_generic T h hg hh hx he,
    S.quotient_ext T h hg hh hx he⟩

end Idempotent_Ultrafilters.Universe.Site
