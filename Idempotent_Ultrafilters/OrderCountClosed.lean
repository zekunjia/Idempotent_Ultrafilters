module

public import Idempotent_Ultrafilters.OrderClosure
public import Idempotent_Ultrafilters.OrderCount
public import Idempotent_Ultrafilters.RawPathCode
public import Idempotent_Ultrafilters.UniverseSmallUnion

/-!
# Countable closure of end extension with countable fields

The diagonal of a non-strict well-order is its field. This operation is
first-order definable once the ambient set is fixed. It preserves internal
coding of sequences and commutes with unions, so the ground countable
union theorem applies directly to the union of a chain.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.OrderSite

open ForcingName

variable {M : Set V} {A B L : V}

def fieldOf (A L : V) := ZFSet.sep (fun x => ZFSet.pair x x ∈ L) A

theorem fieldOf_mem (h : TransitiveZF M) (ha : A ∈ M) (hl : L ∈ M) :
    fieldOf A L ∈ M := by
  obtain ⟨Y,hy,he⟩ := ((Term.param hl).relation (first M 0) (first M 0) h).separate h ha
  have eq : fieldOf A L = Y := by
    apply ZFSet.ext
    intro z
    rw [fieldOf,ZFSet.mem_sep,he]
  rwa [eq]

theorem fieldOf_term (h : TransitiveZF M) (ha : A ∈ M) : Endomap M (fieldOf A) := by
  intro k f hf
  apply Term.of_graph (fun v hv => fieldOf_mem h ha (hf.closed v hv))
  let z := first M (k+1)
  have test := (z.mem (first M k).weaken).iff
    ((z.mem (Term.param ha)).and (hf.weaken.weaken.relation z z h))
  apply test.all.congr
  intro v hv
  simp only [drop_cons,Fin.cons_zero]
  constructor
  · intro e
    apply h.extensionality (hv 0) (fieldOf_mem h ha (hf.closed _ (fun i => hv i.succ)))
    intro x hx
    rw [fieldOf,ZFSet.mem_sep]
    exact e x hx
  · intro e _ _
    rw [e,fieldOf,ZFSet.mem_sep]
    rfl

theorem fieldOf_eq (h : TransitiveZF M) (hb : B ∈ M) (hsub : B ⊆ A)
    (ho : IndexOrder M B L) (he : ∀ z ∈ L, ∃ x ∈ B, ∃ y ∈ B, z = ZFSet.pair x y) :
    fieldOf A L = B := by
  apply ZFSet.ext
  intro z
  rw [fieldOf,ZFSet.mem_sep]
  constructor
  · rintro ⟨_,hz⟩
    obtain ⟨x,hx,_,_,e⟩ := he _ hz
    exact (ZFSet.pair_inj.mp e).1.symm ▸ hx
  · exact fun hz => ⟨hsub hz,(ho.comparable h hb hz hz).elim id id⟩

theorem fieldOf_union (A : V) (s : ℕ → V) :
    fieldOf A (ZFSet.sUnion (ZFSet.range s)) =
      ZFSet.sUnion (ZFSet.range (fun i => fieldOf A (s i))) := by
  apply ZFSet.ext
  intro z
  rw [fieldOf,ZFSet.mem_sep,ZFSet.mem_sUnion,ZFSet.mem_sUnion]
  constructor
  · rintro ⟨hz,L,hL,he⟩
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hL
    exact ⟨fieldOf A (s i),ZFSet.mem_range.mpr ⟨i,rfl⟩,ZFSet.mem_sep.mpr ⟨hz,he⟩⟩
  · rintro ⟨B,hB,hz⟩
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hB
    obtain ⟨ha,he⟩ := ZFSet.mem_sep.mp hz
    exact ⟨ha,_,ZFSet.mem_range.mpr ⟨i,rfl⟩,he⟩

theorem Short.small_field (h : TransitiveZF M) (hs : Short M A L) :
    SmallSet M (fieldOf A L) := by
  obtain ⟨B,hb,he,ho,hg,hb'⟩ := hs
  rwa [fieldOf_eq h hb he ho hg]

/-- It suffices that the ground proves countable unions of countable
sets to be countable, for sequences coded by ground graphs. -/
theorem closedQ_of_union (h : TransitiveZF M) (ha : A ∈ M)
    (hu : ∀ s : ℕ → V, omegaGraph s ∈ M → (∀ n, SmallSet M (s n)) →
      SmallSet M (ZFSet.sUnion (ZFSet.range s))) : (countSite h ha).Closed := by
  intro s hs hle
  let t : ℕ → V := fun i => (s i).val.val
  change omegaGraph t ∈ M at hs
  have hd := Fusion.range_mem h hs
  have hv (L) (hl : L ∈ ZFSet.range t) : Valid M A L := by
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hl
    exact (s i).val.valid
  have hg := chain_directed (s := fun i => (s i).val) (fun i => hle i)
  obtain ⟨⟨C,hc,hsub,ho,he⟩,hend⟩ := valid_union h ha hd hv hg
  have hs' := Site.map_omega h hs (fieldOf_term h ha)
  have sm : SmallSet M C := by
    rw [← fieldOf_eq h hc hsub ho he,fieldOf_union]
    exact hu _ hs' (fun i => (s i).property.small_field h)
  have short : Short M A (ZFSet.sUnion (ZFSet.range t)) := ⟨C,hc,hsub,ho,he,sm⟩
  refine ⟨condition _ (h.unions _ hd) short,fun i => ?_⟩
  rw [leQ_iff,condition_code]
  exact hend _ (ZFSet.mem_range.mpr ⟨i,rfl⟩)

theorem closedQ (h : TransitiveZF M) (hc : DependentChoice M) {A : V} (ha : A ∈ M) :
    (countSite h ha).Closed :=
  closedQ_of_union h ha (fun _ hs ht => SmallSet.union h hc hs ht)

end Idempotent_Ultrafilters.Universe.OrderSite
