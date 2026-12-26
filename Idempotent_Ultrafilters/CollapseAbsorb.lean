module

public import Idempotent_Ultrafilters.WireAbsorb
public import Idempotent_Ultrafilters.MathiasFactor
public import Idempotent_Ultrafilters.CollapsePredicate

/-! # Comparison of collapse truth across a small forcing -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Collapse

variable {D : Set V} {K a b d : V} {G : Set (P K)}

theorem absorb_small (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
    (sub : M ⊆ N) (hn : TransitiveZF N) (hb : b ∈ K) (hd : d ∈ M) (eu : K = b ∪ d)
    {I : Type} [Preorder I] (U : Site N I) (hs : ∃ A ∈ D, U.carrier ⊆ A)
    {F : Set I} (hf : U.GroundGeneric F) {W : Set V} (hw : TransitiveZF W)
    (eq : U.ext F = W) (hw' : d ∈ W) {H : Set (P d)} (hh : (site hw hw').GroundGeneric H) :
    ∃ J, (site hn (sub hd)).GroundGeneric J ∧ (site hn (sub hd)).ext J = (site hw hw').ext H := by
  obtain ⟨A,ha,ha'⟩ := hs
  obtain ⟨X,hx,xb,⟨u⟩⟩ := e.ports h hc ha hb
  have xd := (ZFSet.mem_union.mp (show X ∈ b ∪ d by rwa [← eu])).resolve_left xb
  exact Wire.absorb_tail U hn (sub hd) xd (u.restrict sub ha') hf hw eq hw' hh

theorem replace_prefix (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
    (sub : M ⊆ N) (hn : TransitiveZF N) (hb : b ∈ K) (hd : d ∈ M) (eu : K = b ∪ d)
    (ed : ∀ X ∈ b, X ∉ d) (hg : (site hn (sub e.height)).GroundGeneric G) :
    ∃ J, (site hn (sub hd)).GroundGeneric J ∧
      (site hn (sub hd)).ext J = (site hn (sub e.height)).ext G := by
  have mb := h.transitive e.height hb
  have bh := sub mb
  let T := site hn bh
  have tg := trace_generic hn (sub e.height) bh (e.ordinal.subset_of_mem hb) hg
  have ht := T.generic_extension hn tg
  have hdt := T.includes hn tg.1 (sub hd)
  have ht' := tail_generic hn (sub e.height) bh (sub hd) eu ed hg ht hdt
  have eq := tail_ext hn (sub e.height) bh (sub hd) eu ed hg ht hdt
  have car : T.carrier ⊆ (site h mb).carrier := by
    intro z hz
    obtain ⟨p,rfl⟩ := (T.elements z).mp hz
    exact (site h mb).point p
  obtain ⟨J,hJ,eJ⟩ := absorb_small e h hc sub hn hb hd eu T ⟨_,e.carrier h hb,car⟩
    tg ht rfl hdt ht'
  exact ⟨J,hJ,eJ.trans eq.symm⟩

end Collapse

end Idempotent_Ultrafilters.Universe
