module

public import Idempotent_Ultrafilters.MathiasFactorBase

/-!
# Factoring the collapse through a Mathias real

An infinite Mathias real lying in the full collapse occurs already in a
bounded stage. Above the given initial segment the intervening rows split
into the Mathias extension and a quotient with carrier bounded by a set
in the inaccessible cut. The untouched tail is again the collapse on
the remaining rows.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName

variable {M D : Set V} {K a : V} {G : Set (P K)}

theorem mathias_factor (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) (ha : a ∈ K)
    {H : Set (Mathias.Condition ((site h (h.transitive e.height ha)).ext (trace a G)))}
    (hh : (Mathias.site (stage_zf e h hg ha)).GroundGeneric H)
    (hy : Mathias.path H ∈ reals ((site h e.height).ext G)) :
    let T := Mathias.site (stage_zf e h hg ha)
    ∃ b : V, ∃ hb : b ∈ K, a ⊆ b ∧
      (∃ I : Type, ∃ _ : Preorder I, ∃ U : Site (T.ext H) I, ∃ F,
        (∃ A ∈ D, U.carrier ⊆ A) ∧ U.GroundGeneric F ∧
        U.ext F = (site h (h.transitive e.height hb)).ext (trace b G)) ∧
      (∃ d ∈ M, K = b ∪ d ∧ (∀ X ∈ b, X ∉ d) ∧
        ∃ hd : d ∈ (site h (h.transitive e.height hb)).ext (trace b G),
          (site (stage_zf e h hg hb) hd).GroundGeneric (trace d G) ∧
          (site (stage_zf e h hg hb) hd).ext (trace d G) = (site h e.height).ext G) := by
  intro T
  obtain ⟨c,hc',hyc⟩ := real_stage e h hc hg hy
  obtain ⟨b,hb,hab,hcb⟩ := common_bound e ha hc'
  refine ⟨b,hb,hab,?_,remaining_rows h e.height (h.transitive e.height hb)
    (e.ordinal.subset_of_mem hb) hg (stage_zf e h hg hb)⟩
  have hn := stage_zf e h hg ha
  have hyb : Mathias.path H ∈ reals ((site h (h.transitive e.height hb)).ext (trace b G)) :=
    stage_up e h hg hc' hb hcb hyc
  have hl := Mathias.labels_of_path hn (stage_zf e h hg hb) (stage_up e h hg ha hb hab) hh hyb
  obtain ⟨d,hd,es,hg',ee⟩ := interval_rows e h hg ha hb hab
  rw [← ee] at hl
  obtain ⟨C,U,hu,_,_,hf,eq⟩ := (site hn hd).factor T hn hg' hh hl
  exact ⟨C,inferInstance,U,_,⟨_,e.carrier h hb,fun _ hz => es (hu hz)⟩,hf,eq.trans ee⟩

end Idempotent_Ultrafilters.Universe.Collapse
