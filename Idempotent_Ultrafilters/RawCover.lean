module

public import Idempotent_Ultrafilters.RawValuation
public import Idempotent_Ultrafilters.UniverseCover
public import Idempotent_Ultrafilters.UniverseChoice

/-!
# Transferring a real-tagged cover through valuation

A ground cover of the subnames of x, followed by evaluation, covers the
elements of the value of x. The composed graph is formed by replacement
in the extension. Values of the graph outside the required range and at
new real tags need not be prescribed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)

private theorem valuation_graph (h : TransitiveZF M) {G : Set P} (hg : IsFilter G)
    {A : V} (ha : A ∈ M) :
    ∃ t ∈ S.ext G, Functional t ∧ ∀ a ∈ A, ZFSet.pair a (S.value G a) ∈ t := by
  refine ⟨_,S.valuation h hg ha,?_,fun a e => ZFSet.mem_range.mpr ⟨⟨a,e⟩,rfl⟩⟩
  intro a b c hb hc
  obtain ⟨x,hx⟩ := ZFSet.mem_range.mp hb
  obtain ⟨y,hy⟩ := ZFSet.mem_range.mp hc
  obtain ⟨ex,eb⟩ := ZFSet.pair_inj.mp hx
  obtain ⟨ey,ec⟩ := ZFSet.pair_inj.mp hy
  exact eb.symm.trans ((congrArg (S.value G) (ex.trans ey.symm)).trans ec)

/-- Transfer along the inclusion into the extension, given preservation
of the index orders used by ground covers. -/
theorem cover (h : TransitiveZF M) {G : Set P} (hg : IsFilter G)
    (hN : TransitiveZF (S.ext G)) (hc : Cover M)
    (hup : ∀ {W L : V}, IndexOrder M W L → TransitiveZF M →
      W ∈ M → L ∈ M → IndexOrder (S.ext G) W L) :
    Cover (S.ext G) := by
  intro A hA
  obtain ⟨x,hx,rfl⟩ := (S.mem_ext G _).mp hA
  have hs : subs x ∈ M := h.unions _ (h.unions _ hx)
  obtain ⟨W,hw,L,hl,ho,F,hf,hF,hcov⟩ := hc (subs x) hs
  obtain ⟨t,ht,hu,hval⟩ := S.valuation_graph h hg hs
  have inc := S.includes h hg
  let f := fun z => applyGraph t (applyGraph F z)
  have hd : Endomap (S.ext G) f := fun hz =>
    (Term.param ht).app ((Term.param (inc hf)).app hz hN (fun _ _ => hF))
      hN (fun _ _ => hu)
  obtain ⟨B,hB,hbound⟩ := Fusion.bound hN (inc hw) (reals_mem hN)
  obtain ⟨g,hg',hfg,he⟩ := hd.graph hN hB
  refine ⟨W,inc hw,L,inc hl,hup ho h hw hl,g,hg',hfg,?_⟩
  intro y hy
  obtain ⟨p,_,a,ha,rfl⟩ := (S.mem_value G x y).mp hy
  have hsub : a ∈ subs x := child ha
  obtain ⟨w,hw',X,hX,hcode⟩ := hcov a hsub
  have hr : X ∈ reals (S.ext G) := inc (mem_reals.mp hX)
  have e : f (ZFSet.pair w (real X)) = S.value G a := by
    unfold f
    rw [hF.apply_eq hcode,hu.apply_eq (hval a hsub)]
  exact ⟨w,hw',X,hr,e ▸ he _ (hbound w hw' _ (mem_family.mpr hr))⟩

end Idempotent_Ultrafilters.Universe.Site
