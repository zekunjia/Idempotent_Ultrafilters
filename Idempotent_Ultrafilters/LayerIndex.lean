module

public import Idempotent_Ultrafilters.LayerIndexNamed
public import Idempotent_Ultrafilters.RawGather

/-!
# The ordinal order type of the predecessor layers

The index map strictly preserves and reflects membership. To obtain the
layer at an ordinal below a given index, take the least layer containing
the ordinal. Its index cannot have any further members, since every
member of the index occurs in a strictly earlier layer.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {X Y a : V}

namespace Hierarchy

theorem Layer.predecessor (hx : Layer M X) (h : TransitiveZF M)
    (ha : a ∈ ZFSet.sUnion X) : ∃ T ∈ X, Layer M T ∧ a ∈ T := by
  have hm := hx.mem h
  obtain ⟨C,hc,he,hs⟩ := hx
  obtain ⟨z,hz,ha⟩ := ZFSet.mem_sUnion.mp ha
  have hzm := h.transitive hm hz
  obtain ⟨T,_,ht,htx,hat⟩ := (hs X hm he z hzm).mp hz a (h.transitive hzm ha) ha
  exact ⟨T,htx,⟨C,hc,ht,hs⟩,hat⟩

theorem Layer.index_ordinal (hx : Layer M X) (h : TransitiveZF M) :
    (layerIndex X).IsOrdinal := by
  apply ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr
  refine ⟨?_,fun _ hy => (mem_ordinalPart.mp hy).2⟩
  intro y hy z hz
  obtain ⟨hu,ho⟩ := mem_ordinalPart.mp hy
  obtain ⟨t,ht,he⟩ := ZFSet.mem_sUnion.mp hu
  exact mem_ordinalPart.mpr ⟨ZFSet.mem_sUnion.mpr ⟨y,hx.transitive h ht he,hz⟩,ho.mem hz⟩

theorem Layer.index_mem (hx : Layer M X) (h : TransitiveZF M) :
    layerIndex X ∈ X := by
  have hm := hx.mem h
  obtain ⟨C,hc,he,hs⟩ := hx
  apply (hs X hm he _ (layerIndex_mem h hm)).mpr
  intro a ha hi
  obtain ⟨z,hz,haz⟩ := ZFSet.mem_sUnion.mp (mem_ordinalPart.mp hi).1
  exact (hs X hm he z (h.transitive hm hz)).mp hz a ha haz

theorem Layer.index_strict (hx : Layer M X) (h : TransitiveZF M) (he : X ∈ Y) :
    layerIndex X ∈ layerIndex Y :=
  mem_ordinalPart.mpr ⟨ZFSet.mem_sUnion.mpr ⟨X,he,hx.index_mem h⟩,hx.index_ordinal h⟩

theorem Layer.index_injective (hx : Layer M X) (hy : Layer M Y) (h : TransitiveZF M)
    (he : layerIndex X = layerIndex Y) : X = Y := by
  rcases hx.compare hy h with e|e|e
  · have t := hx.index_strict h e
    rw [he] at t
    exact (ZFSet.mem_irrefl _ t).elim
  · exact e
  · have t := hy.index_strict h e
    rw [he] at t
    exact (ZFSet.mem_irrefl _ t).elim

theorem Layer.index_iff (hx : Layer M X) (hy : Layer M Y) (h : TransitiveZF M) :
    layerIndex X ∈ layerIndex Y ↔ X ∈ Y := by
  refine ⟨fun ht => ?_,hx.index_strict h⟩
  rcases hx.compare hy h with e|rfl|e
  · exact e
  · exact (ZFSet.mem_irrefl _ ht).elim
  · exact (ZFSet.mem_asymm ht (hy.index_strict h e)).elim

theorem index_of_least (h : TransitiveZF M) (ho : a.IsOrdinal)
    (hy : Least M (fun x Z => x ∈ Z) a Y) : layerIndex Y = a := by
  apply ZFSet.ext
  intro b
  constructor
  · intro hb
    obtain ⟨hu,hb'⟩ := mem_ordinalPart.mp hb
    obtain ⟨T,ht,hl,hbt⟩ := hy.1.1.predecessor h hu
    have hn : a ∉ T := fun he => hy.2 T (hl.mem h) ht ⟨hl,he⟩
    rcases hb'.mem_trichotomous ho with e|rfl|e
    · exact e
    · exact (hn hbt).elim
    · exact (hn (hl.transitive h hbt e)).elim
  · intro he
    exact mem_ordinalPart.mpr ⟨ZFSet.mem_sUnion.mpr ⟨a,hy.1.2,he⟩,ho.mem he⟩

theorem Layer.index_onto (hx : Layer M X) (h : TransitiveZF M)
    (ha : a ∈ layerIndex X) : ∃ T ∈ X, Layer M T ∧ layerIndex T = a := by
  obtain ⟨hu,ho⟩ := mem_ordinalPart.mp ha
  obtain ⟨z,hz,he⟩ := ZFSet.mem_sUnion.mp hu
  obtain ⟨T,ht⟩ := exists_least (P := fun x Z => x ∈ Z) (X := X) (x := a)
    ⟨hx,hx.transitive h hz he⟩
  have eq := index_of_least h ho ht
  exact ⟨T,(ht.1.1.index_iff hx h).mp (by rwa [eq]),ht.1.1,eq⟩

/-- The entire isomorphism, not just each individual value, is internal. -/
theorem Layer.index_graph (hx : Layer M X) (h : TransitiveZF M) :
    ∃ g ∈ M, ∀ T o, ZFSet.pair T o ∈ g ↔ T ∈ X ∧ Layer M T ∧ layerIndex T = o := by
  let R (T o : V) := Layer M T ∧ layerIndex T = o
  have hd : Named M ∅ (fun v : Env 2 => R (v 0) (v 1)) :=
    (layer_test (top M ∅ 1)).and ((layerIndex_named h (top M ∅ 1)).eq (top M ∅ 0).weaken)
  obtain ⟨g,hg,he⟩ := relation_set h (hx.mem h) (layerIndex_mem h (hx.mem h))
    (R := R) hd.forget
  refine ⟨g,hg,fun T o => (he _).trans ?_⟩
  constructor
  · rintro ⟨t,ht,z,_,hz,eq⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    exact ⟨ht,hz⟩
  · rintro ⟨ht,hl,rfl⟩
    exact ⟨_,ht,_,hl.index_strict h ht,⟨hl,rfl⟩,rfl⟩

/-- Order isomorphism for the strict membership relations on the two
domains. No auxiliary enumeration of layers is chosen. -/
theorem Layer.index_iso (hx : Layer M X) (h : TransitiveZF M) :
    ∃ e : {T : V // T ∈ X ∧ Layer M T} ≃ {o : V // o ∈ layerIndex X},
      (∀ t, (e t).val = layerIndex t.val) ∧
      ∀ t u, (e t).val ∈ (e u).val ↔ t.val ∈ u.val := by
  let f : {T : V // T ∈ X ∧ Layer M T} → {o : V // o ∈ layerIndex X} :=
    fun t => ⟨_,t.2.2.index_strict h t.2.1⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun t u e => Subtype.ext (t.2.2.index_injective u.2.2 h (congrArg Subtype.val e))
    · intro o
      obtain ⟨T,ht,hl,he⟩ := hx.index_onto h o.2
      exact ⟨⟨T,ht,hl⟩,Subtype.ext he⟩
  exact ⟨Equiv.ofBijective f hf,fun _ => rfl,fun t u => t.2.2.index_iff u.2.2 h⟩

end Hierarchy

theorem layer_named (h : TransitiveZF M) {S : Set V} (ho : ∀ x ∈ M, x.IsOrdinal → x ∈ S)
    {L : V} (hl : Hierarchy.Layer M L) : L ∈ hullOf M S := by
  have hm := Hierarchy.layerIndex_mem h (hl.mem h)
  have hi := ho _ hm (hl.index_ordinal h)
  have x := top M S 0
  refine ⟨hl.mem h,?_⟩
  apply ((Hierarchy.layer_test x).and
    ((Hierarchy.layerIndex_named h x).eq (Expr.param ⟨hm,hi⟩))).congr
  intro v _
  exact ⟨fun he => he.1.index_injective hl h he.2,fun e => by rw [e]; exact ⟨hl,rfl⟩⟩

end Idempotent_Ultrafilters.Universe
