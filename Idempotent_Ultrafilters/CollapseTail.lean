module

public import Idempotent_Ultrafilters.CollapseStages
public import Idempotent_Ultrafilters.CollapseSplit
public import Idempotent_Ultrafilters.RawProduct
public import Idempotent_Ultrafilters.RawIsomorphism

/-! # Genericity of the tail over the initial coordinates -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Collapse

variable {K a b : V} {G : Set (P K)}

theorem complement (h : TransitiveZF M) (hk : K ∈ M) (ha : a ∈ M) (hs : a ⊆ K) :
    ∃ b ∈ M, K = a ∪ b ∧ ∀ X ∈ a, X ∉ b := by
  obtain ⟨b,hb,eb⟩ := ((first M 0).mem (Term.param ha)).neg.separate h hk
  refine ⟨b,hb,ZFSet.ext ?_,fun x hx e => ((eb x).mp e).2 hx⟩
  intro x
  rw [ZFSet.mem_union,eb]
  exact ⟨fun e => or_iff_not_imp_left.mpr (fun hn => ⟨e,hn⟩),
    fun d => d.elim (fun hx => hs hx) And.left⟩

theorem tail_generic (h : TransitiveZF M) (hk : K ∈ M) (ha : a ∈ M) (hb : b ∈ M)
    (eu : K = a ∪ b) (hd : ∀ X ∈ a, X ∉ b) (hg : (site h hk).GroundGeneric G)
    (hn : TransitiveZF ((site h ha).ext (trace a G)))
    (hm : b ∈ (site h ha).ext (trace a G)) :
    (site hn hm).GroundGeneric (trace b G) := by
  obtain ⟨f,hf,eq⟩ := split h hk ha hb eu hd
  let T := (site h ha).prod (site h hb) h
  have ht := (site h hk).map_generic T h f hf hg
  obtain ⟨ea,eb⟩ := eq G hg.1
  refine ⟨eb ▸ Site.snd_filter ht.1,?_⟩
  intro B
  have q := (site h ha).prod_snd_hit (site h hb) h ht (B := B)
  rw [ea,eb] at q
  exact q

end Collapse

end Idempotent_Ultrafilters.Universe
