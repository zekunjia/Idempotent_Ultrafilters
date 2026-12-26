module

public import Idempotent_Ultrafilters.InnerSatisfaction
public import Idempotent_Ultrafilters.ParameterPack
public import Idempotent_Ultrafilters.ReflectFormula
public import Idempotent_Ultrafilters.SeedParams

/-! # Uniform recognition by definitions over reflected stages -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

theorem Expr.union {S : Set V} {k : ℕ} {a : Env k → V}
    (ha : Expr M S a) (h : TransitiveZF M) :
    Expr M S (fun v => ZFSet.sUnion (a v)) := by
  apply Expr.of_graph (fun v hv => h.unions _ (ha.closed v hv))
  have z := top M S (k+1)
  have g := ha.weaken.weaken.someIn h (fun v b => v 0 ∈ b) (z.weaken.mem (top M S (k+2)))
  apply ((z.mem (top M S k).weaken).iff g).all.congr
  intro v hv
  simp only [Fin.cons_zero,drop_cons]
  constructor
  · intro e
    apply h.extensionality (hv 0) (h.unions _ (ha.closed (drop v) (fun i => hv i.succ)))
    exact fun t ht => (e t ht).trans ZFSet.mem_sUnion.symm
  · intro e t _
    rw [e]
    exact ZFSet.mem_sUnion

def Points (M : Set V) (r W a x : V) :=
  x ∈ W ∧ localTruth M r W x a ∧ ∀ y ∈ W, localTruth M r W y a → y = x

variable {S : Set V} {k : ℕ} {r w a x : Env k → V}

theorem points_named (h : TransitiveZF M) [IncludesNumbers S] (hr : Expr M S r)
    (hw : Expr M S w) (ha : Expr M S a) (hx : Expr M S x) :
    Named M S (fun v => Points M (r v) (w v) (a v) (x v)) := by
  unfold Points
  apply (hx.mem hw).and
  apply (Restricted.localTruth_named h hr hw hx ha).and
  apply hw.allIn h
  have y := top M S k
  exact (Restricted.localTruth_named h hr.weaken hw.weaken y ha.weaken).imp (y.eq hx.weaken)

theorem Points.unique {r W a x y : V} (hx : Points M r W a x) (hy : Points M r W a y) :
    x = y := hy.2.2 _ hx.1 hx.2.1

theorem Points.in_hull (h : TransitiveZF M) [IncludesNumbers S] {r W a x : V}
    (hp : Points M r W a x) (hr : r ∈ hullOf M S) (hw : W ∈ hullOf M S)
    (ha : a ∈ hullOf M S) : x ∈ hullOf M S := by
  refine ⟨h.transitive hw.1 hp.1,?_⟩
  apply (points_named h (hull_expr hr) (hull_expr hw) (hull_expr ha) (top M S 0)).congr
  exact fun _ _ => ⟨fun hy => hy.unique hp,fun he => he.symm ▸ hp⟩

theorem seed_numbers (h : TransitiveZF M) : IncludesNumbers (seedParams M) := by
  refine ⟨Seed.bits h.infinity (fun _ e => e),fun n => Seed.bits (nat_mem_model h n) ?_⟩
  intro t ht
  obtain ⟨i,_,rfl⟩ := mem_nat_iff.mp ht
  exact nat_mem_omega i

end Idempotent_Ultrafilters.Universe
