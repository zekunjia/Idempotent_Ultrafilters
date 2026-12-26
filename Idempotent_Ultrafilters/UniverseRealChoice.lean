module

public import Idempotent_Ultrafilters.UniverseDC
public import Idempotent_Ultrafilters.UniverseContrast

/-! # Selecting among the reals suffices for real-tagged relations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V}

def RealChoice (M : Set V) :=
  ∃ f ∈ M, Functional f ∧ ∀ b ∈ M, b ⊆ family (reals M) → (∃ x, x ∈ b) → applyGraph f b ∈ b

def OrdersReals (M : Set V) :=
  ∃ L ∈ M, IndexOrder M (family (reals M)) L

theorem Tagged.relationChoice (ht : Tagged M) (h : TransitiveZF M)
    (hc : RealChoice M) : RelationChoice M := by
  intro A ha R hr hs
  obtain ⟨f,hf,huf,hp⟩ := hc
  obtain ⟨g,hg,hu,he⟩ := ht _ ha _ hr hs
  obtain ⟨t,hm,hr'⟩ := tag_relation h ha hr hg
  have ds : Endomap M (successors (family (reals M)) t) := successors_definable h (reals_mem h) hm
  let b := successors (family (reals M)) t
  let tag := fun x => applyGraph f (b x)
  have hd : Endomap M tag := fun hx => (Term.param hf).app (ds hx) h (fun _ _ => huf)
  let F := fun x => applyGraph g (ZFSet.pair x (tag x))
  have hF : Endomap M F := fun hx =>
    (Term.param hg).app (hx.pair (hd hx) h) h (fun _ _ => hu)
  obtain ⟨u,hmu,hu',hg'⟩ := hF.graph h ha
  refine ⟨u,hmu,hu',fun x hx => ?_⟩
  obtain ⟨X,hX,he'⟩ := he _ hx
  have hb : real X ∈ b x :=
    mem_successors.mpr ⟨mem_family.mpr hX,(hr' _ hx _ (mem_family.mpr hX)).mpr he'⟩
  have htag : tag x ∈ b x := hp _ (ds.closed (h.transitive ha hx))
    (fun _ e => (mem_successors.mp e).1) ⟨_,hb⟩
  obtain ⟨h1,h2⟩ := mem_successors.mp htag
  obtain ⟨y,hy,hr'',eg⟩ := (hr' _ hx _ h1).mp h2
  have hy' : F x = y := hu.apply_eq eg
  exact ⟨_,hy,hy' ▸ hg' x hx,hr''⟩

end Idempotent_Ultrafilters.Universe
