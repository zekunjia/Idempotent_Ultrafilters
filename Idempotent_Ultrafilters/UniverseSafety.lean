module

public import Idempotent_Ultrafilters.UniverseReals
public import Idempotent_Ultrafilters.UniverseLogic
public import Mathlib.Logic.Function.Iterate

/-!
# Ground traces of iterated unions

A set is safe if the natural numbers occurring at each finite depth agree
with those in some ground set. Different depths may have different ground
witnesses. Safety is preserved under unions and unordered pairing.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Function

variable {M : Set V} {x y : V}

def Safe (M : Set V) (x : V) :=
  ∀ k : ℕ, ∃ y ∈ M, ∀ n, nat n ∈ ZFSet.sUnion^[k] x ↔ nat n ∈ y

theorem safe_ground (h : TransitiveZF M) {x} (hx : x ∈ M) : Safe M x := by
  intro k
  refine ⟨ZFSet.sUnion^[k] x,?_,fun _ => Iff.rfl⟩
  induction k with
  | zero => exact hx
  | succ i ih =>
    rw [iterate_succ_apply']
    exact h.unions _ ih

theorem Safe.union (hx : Safe M x) : Safe M (ZFSet.sUnion x) := fun k => hx (k+1)

private theorem singleton_trace (h : TransitiveZF M) (x : V) :
    ∃ a ∈ M, ∀ n, nat n = x ↔ nat n ∈ a := by
  by_cases hx : x ∈ M
  · exact ⟨_,h.pairing x hx x hx,fun _ => by simp⟩
  · refine ⟨∅,h.empty,fun n => iff_of_false ?_ (ZFSet.notMem_empty _)⟩
    intro he
    exact hx (he ▸ nat_mem_model h n)

theorem iter_union (k : ℕ) (x y : V) :
    ZFSet.sUnion^[k] (x ∪ y) = ZFSet.sUnion^[k] x ∪ ZFSet.sUnion^[k] y := by
  induction k with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply',iterate_succ_apply',iterate_succ_apply',ih]
    apply ZFSet.ext
    intro z
    simp only [ZFSet.mem_sUnion,ZFSet.mem_union]
    constructor
    · rintro ⟨w,hw|hw,e⟩
      · exact Or.inl ⟨w,hw,e⟩
      · exact Or.inr ⟨w,hw,e⟩
    · rintro (⟨w,hw,e⟩|⟨w,hw,e⟩)
      · exact ⟨w,Or.inl hw,e⟩
      · exact ⟨w,Or.inr hw,e⟩

theorem Safe.pair (hx : Safe M x) (hy : Safe M y) (h : TransitiveZF M) :
    Safe M ({x,y} : V) := by
  intro k
  cases k with
  | zero =>
    obtain ⟨a,ha,he⟩ := singleton_trace h x
    obtain ⟨b,hb,hf⟩ := singleton_trace h y
    refine ⟨_,h.unions _ (h.pairing a ha b hb),fun n => ?_⟩
    rw [iterate_zero_apply,ZFSet.mem_pair,ZFSet.sUnion_pair,ZFSet.mem_union,he,hf]
  | succ i =>
    obtain ⟨a,ha,he⟩ := hx i
    obtain ⟨b,hb,hf⟩ := hy i
    refine ⟨_,h.unions _ (h.pairing a ha b hb),fun n => ?_⟩
    rw [iterate_succ_apply,ZFSet.sUnion_pair,iter_union,ZFSet.mem_union,
      ZFSet.sUnion_pair,ZFSet.mem_union,he,hf]

end Idempotent_Ultrafilters.Universe
