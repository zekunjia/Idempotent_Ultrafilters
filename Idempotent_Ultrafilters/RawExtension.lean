module

public import Idempotent_Ultrafilters.RawBasic
public import Idempotent_Ultrafilters.RawImage
public import Idempotent_Ultrafilters.UniverseCatalogue

/-! # Set forcing over a transitive ZF ground domain -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)


open ForcingName.Formula

variable {G : Set P}

/-- No closure condition on a separate universe of names is required. -/
theorem extension (h : TransitiveZF M) (hg : IsFilter G)
    (hm : Meets G (catalogue S.names)) : TransitiveZF (S.ext G) := by
  have ht : ∀ {x y : V}, x ∈ S.ext G → y ∈ x → y ∈ S.ext G :=
    fun hx hy => (S.hereditary h).transitive hx hy
  have hs := S.separation h (S.atoms h) hg hm
  exact ⟨ht,S.includes h hg h.infinity,S.pairing h hg,S.unions h hg,
    S.power h (S.atoms h).mem hg hm,hs,replaces_of_collects ht hs (S.collects h hg hm)⟩

theorem exists_extension (h : TransitiveZF M) (hc : M.Countable) (p : P) :
    ∃ G, IsFilter G ∧ p ∈ G ∧ Meets G (catalogue S.names) ∧
      (S.ext G).Countable ∧ TransitiveZF (S.ext G) ∧ M ⊆ S.ext G ∧
      ZFSet.range (fun q : G => S.code q.val) ∈ S.ext G := by
  let : Countable P := S.countable h hc
  have hd := S.names_countable hc
  obtain ⟨G,hg,hp,hm⟩ :=
    exists_filter p (catalogue_countable_of_hereditary hd (S.hereditary h)) catalogue_dense
  exact ⟨G,hg,hp,hm,hd.image _,S.extension h hg hm,S.includes h hg,S.generic_mem h hg⟩

end Idempotent_Ultrafilters.Universe.Site
