module

public import Idempotent_Ultrafilters.UniverseZorn
public import Mathlib.SetTheory.ZFC.Rank

/-! # Ground coding of a set forcing order -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

structure Site (M : Set V) (P : Type) [Preorder P] where
  carrier : V
  code : P → V
  inj : Function.Injective code
  inside : carrier ∈ M
  elements : ∀ z, z ∈ carrier ↔ ∃ p, code p = z
  refines : V → V → Prop
  law : ∀ p q, refines (code p) (code q) ↔ p ≤ q
  test : ∀ {k : ℕ} {f g : Env k → V}, Term M f → Term M g →
    Definable M (fun v => refines (f v) (g v))

namespace Site

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)

theorem point (p : P) : S.code p ∈ S.carrier := (S.elements _).mpr ⟨p,rfl⟩

theorem internal (h : TransitiveZF M) (p : P) : S.code p ∈ M :=
  h.transitive S.inside (S.point p)

include S in
theorem countable (h : TransitiveZF M) (hm : M.Countable) : Countable P := by
  let : Countable M := hm.to_subtype
  exact Function.Injective.countable (f := fun p => (⟨S.code p,S.internal h p⟩ : M))
    (fun _ _ e => S.inj (congrArg Subtype.val e))

theorem child {x a y : V} (e : ZFSet.pair a y ∈ x) :
    y ∈ ZFSet.sUnion (ZFSet.sUnion x) :=
  ZFSet.mem_sUnion.mpr ⟨{a,y},ZFSet.mem_sUnion.mpr
    ⟨_,e,ZFSet.mem_pair.mpr (Or.inr rfl)⟩,ZFSet.mem_pair.mpr (Or.inr rfl)⟩

theorem child_lt {x y : V} (e : y ∈ ZFSet.sUnion (ZFSet.sUnion x)) :
    y.rank < x.rank := by
  obtain ⟨u,hu,e⟩ := ZFSet.mem_sUnion.mp e
  obtain ⟨z,hz,hu⟩ := ZFSet.mem_sUnion.mp hu
  exact (ZFSet.rank_lt_of_mem e).trans
    ((ZFSet.rank_lt_of_mem hu).trans (ZFSet.rank_lt_of_mem hz))

theorem child_inside (h : TransitiveZF M) {x a y : V} (hx : x ∈ M)
    (e : ZFSet.pair a y ∈ x) : y ∈ M :=
  pair_value_mem h hx e

end Site

end Idempotent_Ultrafilters.Universe
