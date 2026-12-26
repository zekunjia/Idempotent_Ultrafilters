module

public import Idempotent_Ultrafilters.CollapseTwins
public import Idempotent_Ultrafilters.MassAtlasRows
public import Idempotent_Ultrafilters.MassSiteCCC
public import Idempotent_Ultrafilters.SampleRecodeNames
public import Idempotent_Ultrafilters.CompareRecode

/-! # Passing from a charged atlas to a small paired site -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Set

variable {M N D : Set V} {K a b : V} {G : Set (P K)}

theorem paired_of_atlas (h : TransitiveZF M) (hc : InternalChoice M) (sub : M ⊆ N)
    {W : Set V} {d : Mass.Space N} {C : V} (mc : C ∈ M) (dc : C ∈ D)
    {f : V → V} (df : Endomap N f) (cov : ∀ x ∈ d.site.carrier, ∃ a ∈ C, f a = x)
    (cn : InternalChoice N) (L : d.Atlas) (sm : SmallSet W L.labels)
    {z : V} (mz : z ∈ L.labels) {w : Mixed.Family} (p : L.Paired z w) :
    PairedSite D W N w := by
  obtain ⟨S,small,iso⟩ := d.site.recode h hc d.model sub mc df cov
  obtain ⟨t,el,comp,tw⟩ := p.names cn mz
  obtain ⟨t',el',complete,tw'⟩ := d.site.recode_names S d.model iso t comp (el.symm ▸ mz) tw
  exact ⟨d.P,inferInstance,inferInstance,S,⟨_,dc,small⟩,
    d.site.recode_ccc S d.model iso (d.ccc cn),t',complete,by rwa [el',el],
    z,by rwa [el',el],tw'⟩

end Idempotent_Ultrafilters.Universe.Collapse
