module

public import Idempotent_Ultrafilters.RawValuation
public import Idempotent_Ultrafilters.UniverseWellOrder
public import Idempotent_Ultrafilters.UniverseOrderAbsolute
public import Idempotent_Ultrafilters.UniverseLeast

/-!
# Choice in arbitrary set-forcing extensions

A family of nonempty sets can be handled with one well-order, namely
a ground well-order on the possible children of a name for the union
of the family. In the extension, choose the least index whose value
belongs to each set. This argument does not require preservation of
the real domain or a designated real parameter.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V}

/-- It suffices to cover the family union by the image of an internally
well-ordered set. The covering map need not be injective. -/
theorem IndexOrder.choice_on_image {W L B : V} {f : V → V} (ho : IndexOrder M W L)
    (h : TransitiveZF M) (hw : W ∈ M) (hl : L ∈ M) (hf : Endomap M f)
    (hb : B ∈ M) (hne : ∀ b ∈ B, ∃ y, y ∈ b)
    (hcov : ∀ y ∈ ZFSet.sUnion B, ∃ x ∈ W, f x = y) :
    ∃ g ∈ M, Functional g ∧ ∀ b ∈ B, ∃ y ∈ b, ZFSet.pair b y ∈ g := by
  obtain ⟨r,hr,hu,hpick⟩ := ho.picks h hw hl
  let fiber (b : V) := ZFSet.sep (fun x => f x ∈ b) W
  have hs : Endomap M fiber := by
    intro k b hbt
    exact WellOrdering.restrictTerm h hw (fun v x => f x ∈ b v)
      ((hf (first M k)).mem hbt.weaken)
  let choose (b : V) := f (applyGraph r (fiber b))
  have hd : Endomap M choose := fun ht =>
    hf ((Term.param hr).app (hs ht) h (fun _ _ => hu))
  obtain ⟨g,hg,hg',hgraph⟩ := hd.graph h hb
  refine ⟨g,hg,hg',fun b hbb => ⟨choose b,?_,hgraph b hbb⟩⟩
  obtain ⟨y,hy⟩ := hne b hbb
  obtain ⟨x,hx,rfl⟩ := hcov y (ZFSet.mem_sUnion.mpr ⟨b,hbb,hy⟩)
  have he : applyGraph r (fiber b) ∈ fiber b :=
    hpick _ (hs.closed (h.transitive hb hbb)) (fun _ hz => (ZFSet.mem_sep.mp hz).1)
      ⟨x,ZFSet.mem_sep.mpr ⟨hx,hy⟩⟩
  exact (ZFSet.mem_sep.mp he).2

namespace Site

variable {P : Type} [Preorder P] (S : Site M P)

theorem full_choice (h : TransitiveZF M) {G : Set P} (hg : IsFilter G)
    (hN : TransitiveZF (S.ext G)) (hc : InternalChoice M) :
    InternalChoice (S.ext G) := by
  intro B hb hne
  obtain ⟨a,ha,he⟩ := (S.mem_ext G _).mp (hN.unions _ hb)
  have hw : subs a ∈ M := h.unions _ (h.unions _ ha)
  obtain ⟨L,hl,ho⟩ := hc.wellOrder h hw
  have ho' : IndexOrder (S.ext G) (subs a) L := ho.upward h hw hl
  let t := ZFSet.range (fun x : {z : V // z ∈ subs a} => ZFSet.pair x.val (S.value G x.val))
  have ht : t ∈ S.ext G := S.valuation h hg hw
  have hu : Functional t := by
    intro x y z hy hz
    obtain ⟨u,eu⟩ := ZFSet.mem_range.mp hy
    obtain ⟨v,ev⟩ := ZFSet.mem_range.mp hz
    obtain ⟨ex,ey⟩ := ZFSet.pair_inj.mp eu
    obtain ⟨ex',ez⟩ := ZFSet.pair_inj.mp ev
    exact ey.symm.trans ((congrArg (S.value G) (ex.trans ex'.symm)).trans ez)
  have hf : Endomap (S.ext G) (applyGraph t) := fun hx =>
    (Term.param ht).app hx hN (fun _ _ => hu)
  have inc := S.includes h hg
  apply ho'.choice_on_image hN (inc hw) (inc hl) hf hb hne
  intro y hy
  rw [← he] at hy
  obtain ⟨_,_,x,hx,rfl⟩ := (S.mem_value G a y).mp hy
  exact ⟨x,child hx,hu.apply_eq (ZFSet.mem_range.mpr ⟨⟨x,child hx⟩,rfl⟩)⟩

end Site

end Idempotent_Ultrafilters.Universe
