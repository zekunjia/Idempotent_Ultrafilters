module

public import Idempotent_Ultrafilters.RelComputed
public import Idempotent_Ultrafilters.RelBox

/-! # Local constancy and regularity on internal reals -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName
open Selective (Near)

variable {M : Set V} {v f : Mixed.Family} {x : Set ℕ}

/-- Local constancy on a cell of a large mask, tested only at internal reals. -/
def Local (M : Set V) (v f : Mixed.Family) (x : Set ℕ) :=
  ∃ D ∈ v, ∀ y ∈ reals M, Near D x y → (x ∈ f ↔ y ∈ f)

/-- Every internal cell admits an internal point of local constancy. -/
def Regular (M : Set V) (v f : Mixed.Family) :=
  ∀ D ∈ v, ∀ w ∈ reals M, ∃ x ∈ reals M, Near D w x ∧ Local M v f x

theorem Local.transport (hl : Local M v f x) :
    ∃ D ∈ v, ∀ y ∈ reals M, Near D x y → Local M v f y ∧ (x ∈ f ↔ y ∈ f) := by
  obtain ⟨D,hd,he⟩ := hl
  refine ⟨D,hd,fun y hy n => ⟨⟨D,hd,fun z hz m => ?_⟩,he y hy n⟩⟩
  exact (he y hy n).symm.trans (he z hz (n.trans m))

theorem local_def (h : TransitiveZF M) (hv : IsUF M v)
    {k : ℕ} {g : Env k → Mixed.Family} {a : Env k → Set ℕ}
    (hg : Term M fun e => family (g e)) (ha : RealTerm M a) :
    Definable M fun e => Local M v (g e) (a e) := by
  have d : Definable M fun e => ∃ D ∈ reals M, D ∈ v ∧
      ∀ y ∈ reals M, Near D (a e) y → (a e ∈ g e ↔ y ∈ g e) := by
    apply exReal h
    have t := (first M k).toReal h
    apply ((t.mem (Term.param hv.internal)).congr fun _ _ => mem_family).and
    apply FilterTest.forallReal h
    have y := (first M (k+1)).toReal h
    apply (near_def h t.weaken ha.weaken.weaken y).imp
    exact ((ha.weaken.weaken.mem hg.weaken.weaken).congr fun _ _ => mem_family).iff
      ((y.mem hg.weaken.weaken).congr fun _ _ => mem_family)
  exact d.congr fun _ _ => ⟨fun ⟨D,_,hd,e⟩ => ⟨D,hd,e⟩,
    fun ⟨D,hd,e⟩ => ⟨D,hv.subset hd,hd,e⟩⟩

theorem regular_def (h : TransitiveZF M) (hv : IsUF M v)
    {k : ℕ} {g : Env k → Mixed.Family} (hg : Term M fun e => family (g e)) :
    Definable M fun e => Regular M v (g e) := by
  have d : Definable M fun e => ∀ D ∈ reals M, D ∈ v →
      ∀ w ∈ reals M, ∃ x ∈ reals M, Near D w x ∧ Local M v (g e) x := by
    apply FilterTest.forallReal h
    have t := (first M k).toReal h
    apply ((t.mem (Term.param hv.internal)).congr fun _ _ => mem_family).imp
    apply FilterTest.forallReal h
    apply exReal h
    have w := ((first M (k+1)).toReal h).weaken
    have x := (first M (k+2)).toReal h
    exact (near_def h t.weaken.weaken w x).and
      (local_def h hv hg.weaken.weaken.weaken x)
  exact d.congr fun _ _ => ⟨fun e D hd => e D (hv.subset hd) hd,fun e D _ => e D⟩

end Idempotent_Ultrafilters.Universe.Rel
