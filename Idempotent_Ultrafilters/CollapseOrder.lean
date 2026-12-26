module

public import Idempotent_Ultrafilters.RawGeneric
public import Idempotent_Ultrafilters.RawFullChoice
public import Idempotent_Ultrafilters.RawOrdinals
public import Idempotent_Ultrafilters.UniverseSmall

/-! # The finite partial function collapse -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Collapse

variable {K X y p : V}

/-- Coordinate X contains entries (n,y) with y drawn from X. -/
def Row (K z : V) :=
  ∃ X ∈ K, ∃ i ∈ ZFSet.omega, ∃ y ∈ X, ZFSet.pair (ZFSet.pair X i) y = z

structure Condition (K : V) where
  val : V
  fin : {z | z ∈ val}.Finite
  graph : Functional val
  row : ∀ z ∈ val, Row K z

instance : Preorder (Condition K) where
  le a b := b.val ⊆ a.val
  le_refl _ := fun _ h => h
  le_trans _ _ _ e f := fun _ h => e (f h)

def start (K : V) : Condition K where
  val := ∅
  fin := by simp
  graph := by simp [Functional]
  row := by simp

theorem Condition.inj : Function.Injective (Condition.val (K := K)) := by
  rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ e
  cases e
  rfl

theorem row_def (h : TransitiveZF M) (hk : K ∈ M) {k : ℕ}
    {a : Env k → V} (ha : Term M a) : Definable M (fun v => Row K (a v)) := by
  unfold Row
  apply Tower.bex h (Term.param hk)
  apply Tower.bex h (Term.param h.infinity)
  have X := (first M k).weaken
  apply Tower.bex h X
  exact ((X.weaken.pair (first M (k+1)).weaken h).pair (first M (k+2)) h).eq
    ha.weaken.weaken.weaken

theorem row_bound (h : TransitiveZF M) (hk : K ∈ M) :
    ∃ U ∈ M, ∀ z, Row K z → z ∈ U := by
  obtain ⟨I,hi,he⟩ := Fusion.bound h hk h.infinity
  obtain ⟨U,hu,hu'⟩ := Fusion.bound h hi (h.unions _ hk)
  refine ⟨U,hu,?_⟩
  rintro _ ⟨X,hx,i,hin,z,hz,rfl⟩
  exact hu' _ (he _ hx _ hin) _ (ZFSet.mem_sUnion.mpr ⟨X,hx,hz⟩)

end Collapse

end Idempotent_Ultrafilters.Universe
