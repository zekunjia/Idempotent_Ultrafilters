module

public import Idempotent_Ultrafilters.RawName
public import Idempotent_Ultrafilters.UniverseCollection
public import Idempotent_Ultrafilters.UniverseTransitive

/-! # Internal relations and simultaneous bounds for partial witnesses -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V}

theorem relation_set (h : TransitiveZF M) {A B : V} (ha : A ∈ M) (hb : B ∈ M)
    {R : V → V → Prop} (hr : Definable M (fun v : Env 2 => R (v 0) (v 1))) :
    ∃ C ∈ M, ∀ z, z ∈ C ↔ ∃ a ∈ A, ∃ b ∈ B, R a b ∧ ZFSet.pair a b = z := by
  obtain ⟨D,hd,hbound⟩ := Fusion.bound h ha hb
  have hp : Definable M (fun v : Env 1 =>
      ∃ a ∈ A, ∃ b ∈ B, R a b ∧ ZFSet.pair a b = v 0) := by
    apply Tower.bex h (Term.param ha)
    apply Tower.bex h (Term.param hb)
    exact (hr.reindex (Fin.cons (1 : Fin 3) (fun _ : Fin 1 => 0))).and
      (((first M 1).weaken.pair (first M 2) h).eq (first M 0).weaken.weaken)
  obtain ⟨C,hc,he⟩ := hp.separate h hd
  refine ⟨C,hc,fun z => (he z).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨a,hx,b,hy,_,rfl⟩
  exact hbound _ hx _ hy

/-- Apply collection only to the pairs for which there exists a witness.
No single-valuedness or choice of a preferred witness is needed. -/
theorem gather (h : TransitiveZF M) {A B : V} (ha : A ∈ M) (hb : B ∈ M)
    {R : V → V → V → Prop} (hr : Definable M (fun v : Env 3 => R (v 0) (v 1) (v 2))) :
    ∃ C ∈ M, ∀ a ∈ A, ∀ b ∈ B, (∃ y ∈ M, R a b y) → ∃ y ∈ C, R a b y := by
  have hd : Definable M (fun v : Env 2 => ∃ y ∈ M, R (v 0) (v 1) y) := by
    apply Hierarchy.exValue
    exact hr.reindex (Fin.cons (1 : Fin 3) (Fin.cons 2 (fun _ : Fin 1 => 0)))
  obtain ⟨D,hD,hpair⟩ := relation_set h ha hb (R := fun x z => ∃ y ∈ M, R x z y) hd
  let Q (z y : V) := ∃ a ∈ A, ∃ b ∈ B, R a b y ∧ ZFSet.pair a b = z
  have hq : Definable M (fun v : Env 2 => Q (v 1) (v 0)) := by
    unfold Q
    apply Tower.bex h (Term.param ha)
    apply Tower.bex h (Term.param hb)
    exact (hr.reindex (Fin.cons (1 : Fin 4) (Fin.cons 0 (fun _ : Fin 1 => 2)))).and
      (((first M 2).weaken.pair (first M 3) h).eq (Term.var M (3 : Fin 4)))
  have total (z) (hz : z ∈ D) : ∃ y ∈ M, Q z y := by
    obtain ⟨a,ha',b,hb',⟨y,hy,he⟩,hp⟩ := (hpair z).mp hz
    exact ⟨y,hy,a,ha',b,hb',he,hp⟩
  obtain ⟨C,hc,hg⟩ := collect h hq hD total
  refine ⟨C,hc,?_⟩
  intro a hx b hy he
  have hh := (hpair _).mpr ⟨a,hx,b,hy,he,rfl⟩
  obtain ⟨y,hY,x,_,w,_,hr',e⟩ := hg _ hh
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
  exact ⟨y,hY,hr'⟩

end Idempotent_Ultrafilters.Universe
