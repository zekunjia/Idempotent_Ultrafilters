module

public import Idempotent_Ultrafilters.Valuation

/-! # A small index for the internal power set -/

@[expose] public section

namespace Idempotent_Ultrafilters.ForcingName

open Set Formula

universe u

variable {P : Type u} [Preorder P] {G : Set P} {D : Set (Name P)}

namespace Name

/-- A table has a set of conditions at each edge of an existing name. -/
def table (x : Name P) (f : x.index → Set P) : Name P :=
  ⟨Σ i : x.index, {p : P // p ≤ x.label i ∧ p ∈ f i},
    fun b => b.2.val, fun b => x.sub b.1⟩

theorem table_subset (hg : IsFilter G) (x : Name P) (f : x.index → Set P) :
    (table x f).val G ⊆ x.val G := by
  apply ZFSet.subset_def.mpr
  intro z hz
  obtain ⟨⟨i,p,h,_⟩,hp,e⟩ := mem_val.mp hz
  exact mem_val.mpr ⟨i,hg.upward hp h,e⟩

def against (x y : Name P) : x.index → Set P :=
  fun i => {p | ((x.sub i).membership y).forces p}

theorem table_inter (hd : Hereditary D) (hg : IsFilter G) (hm : Meets G (catalogue D))
    {x y : Name P} (hx : x ∈ D) (hy : y ∈ D) (z : ZFSet.{u}) :
    z ∈ (x.table (x.against y)).val G ↔ z ∈ x.val G ∧ z ∈ y.val G := by
  let e : Fin 1 → Name P := fun _ => y
  have h := mem_cut hd hg hm hx (.mem 0 1 : Formula 2) (e := e) (fun _ => hy) z
  exact h

/-- The collection is indexed by tables, not by all names. Only tables
with an admitted subname occur. -/
def power (D : Set (Name P)) (x : Name P) : Name P :=
  collect fun f : {f : x.index → Set P // x.table f ∈ D} => x.table f.val

theorem mem_power (hd : Hereditary D) (hg : IsFilter G) (hm : Meets G (catalogue D))
    {x : Name P} (hx : x ∈ D) (hc : ∀ y ∈ D, x.table (x.against y) ∈ D)
    (z : ZFSet.{u}) : z ∈ (power D x).val G ↔ z ∈ model D G ∧ z ⊆ x.val G := by
  rw [power,mem_collect hg.inhabited]
  constructor
  · rintro ⟨⟨f,hf⟩,rfl⟩
    exact ⟨mem_image_of_mem _ hf,table_subset hg x f⟩
  · rintro ⟨⟨y,hy,rfl⟩,hs⟩
    refine ⟨⟨x.against y,hc y hy⟩,ZFSet.ext fun t => ?_⟩
    exact (table_inter hd hg hm hx hy t).trans ⟨And.right,fun h => ⟨hs h,h⟩⟩

end Name

end Idempotent_Ultrafilters.ForcingName
