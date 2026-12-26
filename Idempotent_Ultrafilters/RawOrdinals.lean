module

public import Idempotent_Ultrafilters.RawConstant
public import Idempotent_Ultrafilters.UniverseCollection
public import Mathlib.SetTheory.ZFC.Ordinal

/-! # Preservation of ordinals by valuation of set-forcing names

The ordinal part of each certified cumulative layer has the rank of
the full layer. This gives an internal ordinal strictly bounding the
rank of every ground code. Evaluation cannot increase that rank.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {k : ℕ}

namespace Hierarchy

theorem transitive_def (h : TransitiveZF M) {x : Env k → V} (hx : Term M x) :
    Definable M (fun e => (x e).IsTransitive) := by
  change Definable M (fun e => ∀ y ∈ x e, y ⊆ x e)
  apply Tower.ball h hx
  exact Tower.sub h (first M k) hx.weaken

theorem ordinal_def (h : TransitiveZF M) {x : Env k → V} (hx : Term M x) :
    Definable M (fun e => (x e).IsOrdinal) := by
  simp only [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  apply (transitive_def h hx).and
  apply Tower.ball h hx
  exact transitive_def h (first M k)

def ordinalPart (X : V) : V := ZFSet.sep ZFSet.IsOrdinal X

@[simp] theorem mem_ordinalPart {X y : V} :
    y ∈ ordinalPart X ↔ y ∈ X ∧ y.IsOrdinal := ZFSet.mem_sep

theorem ordinalPart_mem (h : TransitiveZF M) {X : V} (hx : X ∈ M) :
    ordinalPart X ∈ M := by
  obtain ⟨Y,hy,he⟩ := (ordinal_def h (first M 0)).separate h hx
  have e : Y = ordinalPart X := ZFSet.ext fun y => (he y).trans mem_ordinalPart.symm
  rwa [← e]

theorem Layer.ordinalPart_ordinal {X : V} (hx : Layer M X) (h : TransitiveZF M) :
    (ordinalPart X).IsOrdinal := by
  apply ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr
  refine ⟨?_,fun _ hy => (mem_ordinalPart.mp hy).2⟩
  intro y hy z hz
  obtain ⟨hyx,hyo⟩ := mem_ordinalPart.mp hy
  exact mem_ordinalPart.mpr ⟨hx.transitive h hyx hz,hyo.mem hz⟩

/-- The ordinal part of the union of the certified children is itself
an ordinal belonging to the current layer. -/
theorem Layer.ordinal_bound {X C : V} (hx : Layer M X) (h : TransitiveZF M)
    (hc : C ∈ M) (hs : Certificate M C) (hxc : X ∈ C) :
    ∃ o ∈ X, o.IsOrdinal ∧ ∀ T ∈ C, T ∈ X → ordinalPart T ⊆ o := by
  have hm := hx.mem h
  have hd := (ordinal_def h (first M 0)).and
    (covered_def (Term.param hc) (Term.param hm) (first M 0))
  obtain ⟨o,ho,he⟩ := hd.separate h hm
  refine ⟨o,(hs X hm hxc o ho).mpr (fun t _ ht => ((he t).mp ht).2.2),?_,?_⟩
  · apply ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr
    refine ⟨?_,fun t ht => ((he t).mp ht).2.1⟩
    intro t ht z hz
    obtain ⟨htx,hto,T,htm,htc,hTx,htT⟩ := (he t).mp ht
    have hT : Layer M T := ⟨C,hc,htc,hs⟩
    exact (he z).mpr ⟨hx.transitive h htx hz,hto.mem hz,
      T,htm,htc,hTx,hT.transitive h htT hz⟩
  · intro T htc htx y hy
    obtain ⟨hyt,hyo⟩ := mem_ordinalPart.mp hy
    exact (he y).mpr ⟨hx.transitive h htx hyt,hyo,T,h.transitive hm htx,htc,htx,hyt⟩

/-- No loss of rank when restricting a cumulative layer to its ordinals. -/
theorem Layer.rank_ordinalPart {X : V} (hx : Layer M X) (h : TransitiveZF M) :
    (ordinalPart X).rank = X.rank := by
  induction X using ZFSet.inductionOn with
  | h X ih =>
    refine le_antisymm (ZFSet.rank_mono (fun _ hy => (mem_ordinalPart.mp hy).1)) ?_
    have hm := hx.mem h
    obtain ⟨C,hc,hxc,hs⟩ := hx
    obtain ⟨o,hox,ho,hb⟩ := Layer.ordinal_bound ⟨C,hc,hxc,hs⟩ h hc hs hxc
    apply ZFSet.rank_le_iff.mpr
    intro z hz
    have ho' : o ∈ ordinalPart X := mem_ordinalPart.mpr ⟨hox,ho⟩
    apply lt_of_le_of_lt _ (ZFSet.rank_lt_of_mem ho')
    apply ZFSet.rank_le_iff.mpr
    intro t ht
    have hzm := h.transitive hm hz
    obtain ⟨T,_,htc,hTx,htt⟩ := (hs X hm hxc z hzm).mp hz t (h.transitive hzm ht) ht
    have hT : Layer M T := ⟨C,hc,htc,hs⟩
    exact (ZFSet.rank_lt_of_mem htt).trans_le
      ((ih T hTx hT).ge.trans (ZFSet.rank_mono (hb T htc hTx)))

theorem ordinal_above (h : TransitiveZF M) {x : V} (hx : x ∈ M) :
    ∃ o ∈ M, o.IsOrdinal ∧ x.rank < o.rank := by
  obtain ⟨X,hX,hxX⟩ := bounded h hx
  exact ⟨_,ordinalPart_mem h (hX.mem h),hX.ordinalPart_ordinal h,
    (ZFSet.rank_lt_of_mem hxX).trans_eq (hX.rank_ordinalPart h).symm⟩

end Hierarchy

namespace Site

variable {P : Type} [Preorder P] (S : Site M P)

/-- This estimate is valid for arbitrary codes and arbitrary evaluating
sets, with no assumption of genericity. -/
theorem rank_value_le (G : Set P) (x : V) : (S.value G x).rank ≤ x.rank := by
  induction x using wf.induction with
  | h x ih =>
    apply ZFSet.rank_le_iff.mpr
    intro z hz
    obtain ⟨_,_,y,he,rfl⟩ := (S.mem_value G x z).mp hz
    have hlt := child_lt (child he)
    exact (ih y hlt).trans_lt hlt

theorem ordinals (h : TransitiveZF M) {G : Set P} (hg : IsFilter G) :
    ∀ x : V, x.IsOrdinal → (x ∈ S.ext G ↔ x ∈ M) := by
  intro x ho
  refine ⟨?_,fun hx => S.includes h hg hx⟩
  intro hx
  obtain ⟨y,hy,rfl⟩ := (S.mem_ext G x).mp hx
  obtain ⟨o,hm,hord,hlt⟩ := Hierarchy.ordinal_above h hy
  exact h.transitive hm ((ho.rank_lt_iff_mem hord).mp ((S.rank_value_le G y).trans_lt hlt))

end Site
end Idempotent_Ultrafilters.Universe
