module

public import Idempotent_Ultrafilters.SeedParams
public import Idempotent_Ultrafilters.HereditaryHull
public import Idempotent_Ultrafilters.RawOrdinals

/-!
# Parameter-free definitions for cumulative layers and their indices

A certified layer is an internal power set. Its strict predecessors are
indexed by the ordinals in its union, so the index of the layer itself is
the ordinal part of that union. Neither the definition of certification
nor the definition of this index uses a distinguished parameter.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M S : Set V} {k : ℕ}

namespace Hierarchy

theorem covered_named {c x t : Env k → V} (hc : Expr M S c)
    (hx : Expr M S x) (ht : Expr M S t) :
    Named M S (fun v => Covered M (c v) (x v) (t v)) := by
  unfold Covered
  apply Named.someValue
  have hT := top M S k
  exact (hT.mem hc.weaken).and ((hT.mem hx.weaken).and (ht.weaken.mem hT))

theorem rule_named {c x : Env k → V} (hc : Expr M S c) (hx : Expr M S x) :
    Named M S (fun v => Rule M (c v) (x v)) := by
  unfold Rule
  apply Named.allValue
  have hz := top M S k
  apply (hz.mem hx.weaken).iff
  apply Named.allValue
  have ht := top M S (k+1)
  exact (ht.mem hz.weaken).imp (covered_named hc.weaken.weaken hx.weaken.weaken ht)

theorem certificate_named {c : Env k → V} (hc : Expr M S c) :
    Named M S (fun v => Certificate M (c v)) := by
  unfold Certificate
  apply Named.allValue
  have hx := top M S k
  exact (hx.mem hc.weaken).imp (rule_named hc.weaken hx)

theorem layer_test {x : Env k → V} (hx : Expr M S x) :
    Named M S (fun v => Layer M (x v)) := by
  unfold Layer
  apply Named.someValue
  have hc := top M S k
  exact (hx.weaken.mem hc).and (certificate_named hc)

theorem transitive_named (h : TransitiveZF M) {x : Env k → V} (hx : Expr M S x) :
    Named M S (fun v => (x v).IsTransitive) :=
  seedParams.trans_test h hx

theorem ordinal_named (h : TransitiveZF M) {x : Env k → V} (hx : Expr M S x) :
    Named M S (fun v => (x v).IsOrdinal) :=
  seedParams.ordinal_test h hx

def layerIndex (X : V) : V := ordinalPart (ZFSet.sUnion X)

theorem layerIndex_mem (h : TransitiveZF M) {X : V} (hx : X ∈ M) :
    layerIndex X ∈ M :=
  ordinalPart_mem h (h.unions X hx)

theorem layerIndex_named (h : TransitiveZF M) {x : Env k → V} (hx : Expr M S x) :
    Expr M S (fun v => layerIndex (x v)) := by
  apply Expr.of_graph (fun v hv => layerIndex_mem h (hx.closed v hv))
  have z := top M S (k+1)
  have d : Named M S (fun w : Env (k+2) => w 0 ∈ ZFSet.sUnion (x (drop (drop w)))) := by
    simp only [ZFSet.mem_sUnion]
    apply hx.weaken.weaken.someIn h
    exact z.weaken.mem (top M S (k+2))
  apply ((z.mem (top M S k).weaken).iff (d.and (ordinal_named h z))).all.congr
  intro v hv
  simp only [drop_cons,Fin.cons_zero,← mem_ordinalPart]
  exact ⟨h.extensionality (hv 0) (layerIndex_mem h (hx.weaken.closed v hv)),
    fun e _ _ => by rw [e]; rfl⟩

end Hierarchy

/-- A transitive set containing an ordinal and consisting only of ordinals
is obtained by adjoining the ordinal to itself. Thus no definability
assumption on the whole hull is necessary here. -/
theorem ordinal_inner (h : TransitiveZF M) (ho : ∀ x ∈ M, x.IsOrdinal → x ∈ S)
    {x : V} (hx : x ∈ M) (he : x.IsOrdinal) : x ∈ inner M S := by
  have hm := insert_mem h hx hx
  refine ⟨_,hm,ZFSet.mem_insert _ _,?_⟩
  intro y hy
  have hym := h.transitive hm hy
  rcases ZFSet.mem_insert_iff.mp hy with rfl|hy'
  · exact ⟨hull_intro ⟨hym,ho _ hym he⟩,fun _ => ZFSet.mem_insert_of_mem _⟩
  · exact ⟨hull_intro ⟨hym,ho _ hym (he.mem hy')⟩,
      fun _ hz => ZFSet.mem_insert_of_mem _ (he.mem_trans hz hy')⟩

end Idempotent_Ultrafilters.Universe
