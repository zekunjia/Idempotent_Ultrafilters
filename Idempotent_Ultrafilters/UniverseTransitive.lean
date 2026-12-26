module

public import Idempotent_Ultrafilters.UniverseFusion
public import Idempotent_Ultrafilters.UniverseZorn

/-!
# Transitive containers and Cartesian products in a transitive universe

An internal orbit of the union map contains all successive layers of
the downward membership closure. An internal product is obtained by
separating exactly the ordered pairs from a two-power-set bound.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V}

theorem transitive_container (h : TransitiveZF M) {x y : V} (hx : x ∈ M) (hy : y ∈ M) :
    ∃ A ∈ M, x ∈ A ∧ y ∈ A ∧ ∀ b ∈ A, ∀ z ∈ b, z ∈ A := by
  let s := Nat.rec (motive := fun _ => V) ({x,y} : V) (fun _ t => ZFSet.sUnion t)
  have step (n : ℕ) : s (n+1) = ZFSet.sUnion (s n) := rfl
  have hu : Endomap M ZFSet.sUnion := fun ht => Tower.unionTerm h ht
  have hr := Fusion.range_mem h (orbit_mem h hu (h.pairing _ hx _ hy) rfl step)
  have hm (n : ℕ) : s n ∈ ZFSet.range s := ZFSet.mem_range.mpr ⟨n,rfl⟩
  refine ⟨_,h.unions _ hr,?_,?_,?_⟩
  · exact ZFSet.mem_sUnion.mpr ⟨_,hm 0,ZFSet.mem_pair.mpr (Or.inl rfl)⟩
  · exact ZFSet.mem_sUnion.mpr ⟨_,hm 0,ZFSet.mem_pair.mpr (Or.inr rfl)⟩
  · intro b hb z hz
    obtain ⟨a,ha,hb'⟩ := ZFSet.mem_sUnion.mp hb
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp ha
    exact ZFSet.mem_sUnion.mpr ⟨_,hm (n+1),ZFSet.mem_sUnion.mpr ⟨b,hb',hz⟩⟩

theorem descend_pair (h : TransitiveZF M) {x y z : V} (hx : x ∈ M)
    (e : ZFSet.pair y z ∈ x) : y ∈ M ∧ z ∈ M := by
  have hp : ({y,z} : V) ∈ M :=
    h.transitive (h.transitive hx e) (ZFSet.mem_pair.mpr (Or.inr rfl))
  exact ⟨h.transitive hp (ZFSet.mem_pair.mpr (Or.inl rfl)),
    h.transitive hp (ZFSet.mem_pair.mpr (Or.inr rfl))⟩

theorem cross_mem (h : TransitiveZF M) {a b : V} (ha : a ∈ M) (hb : b ∈ M) :
    ∃ t ∈ M, ∀ z, z ∈ t ↔ ∃ x ∈ a, ∃ y ∈ b, ZFSet.pair x y = z := by
  obtain ⟨C,hc,hbound⟩ := Fusion.bound h ha hb
  have hd : Definable M (fun v : Env 1 => ∃ x ∈ a, ∃ y ∈ b, ZFSet.pair x y = v 0) := by
    apply Tower.bex h (Term.param ha)
    apply Tower.bex h (Term.param hb)
    exact ((first M 1).weaken.pair (first M 2) h).eq (first M 0).weaken.weaken
  obtain ⟨t,ht,he⟩ := hd.separate h hc
  refine ⟨t,ht,fun z => (he z).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨x,hx,y,hy,rfl⟩
  exact hbound _ hx _ hy

end Idempotent_Ultrafilters.Universe
