module

public import Idempotent_Ultrafilters.ReflectStages

/-!
# Reflection to an internal cumulative limit

For each membership formula and each starting set in a transitive model,
there is a transitive internal domain containing that set on which the
formula is absolute for all assignments. The reflecting domain is the
union of a single certified layer. The certification is first-order in
the original model, independent of the formula and the starting set.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {n : ℕ}

namespace Reflection

variable {φ : Formula n} {s : ℕ → V} {x : V}

noncomputable def limit (s : ℕ → V) := ZFSet.sUnion (ZFSet.range s)

theorem mem_limit : x ∈ limit s ↔ ∃ i, x ∈ s i := by
  rw [limit,ZFSet.mem_sUnion]
  constructor
  · rintro ⟨X,hx,he⟩
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hx
    exact ⟨i,he⟩
  · exact fun ⟨i,hi⟩ => ⟨_,ZFSet.mem_range.mpr ⟨i,rfl⟩,hi⟩

theorem Chain.transitive (hs : Chain M φ s) (h : TransitiveZF M) :
    ∀ ⦃x y : V⦄, x ∈ limit s → y ∈ x → y ∈ limit s := by
  intro x y hx hy
  obtain ⟨i,hi⟩ := mem_limit.mp hx
  exact mem_limit.mpr ⟨i,(hs.1 i).transitive h hi hy⟩

theorem Chain.layer (hs : Chain M φ s) (h : TransitiveZF M) (hr : ZFSet.range s ∈ M) :
    ∃ L, Hierarchy.Layer M L ∧ limit s = ZFSet.sUnion L := by
  have hl (X) (hx : X ∈ ZFSet.range s) : Hierarchy.Layer M X := by
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hx
    exact hs.1 i
  obtain ⟨L,hL,hp⟩ := Hierarchy.step h hr hl
  have it : limit s ∈ L := (hp _).mpr ⟨h.unions _ hr,fun _ t => t⟩
  refine ⟨L,hL,ZFSet.ext fun x => ⟨fun hx => ZFSet.mem_sUnion.mpr ⟨_,it,hx⟩,?_⟩⟩
  intro hx
  obtain ⟨Y,hy,he⟩ := ZFSet.mem_sUnion.mp hx
  exact ((hp _).mp hy).2 he

theorem localize_limit (hmono : Monotone s)
    {m : ℕ} {v : Env m} (hv : ∀ i, v i ∈ limit s) : ∃ k, ∀ i, v i ∈ s k := by
  choose f hf using fun i => mem_limit.mp (hv i)
  obtain ⟨k,hk⟩ := (Set.finite_range f).bddAbove
  exact ⟨k,fun i => hmono (hk (Set.mem_range_self i)) (hf i)⟩

theorem Chain.monotone (hs : Chain M φ s) (h : TransitiveZF M) : Monotone s :=
  monotone_nat_of_le_succ fun i _ hx => (hs.1 (i+1)).transitive h (hs.2 i).1 hx

theorem Chain.localize (hs : Chain M φ s) (h : TransitiveZF M)
    {m : ℕ} {v : Env m} (hv : ∀ i, v i ∈ limit s) : ∃ k, ∀ i, v i ∈ s k :=
  localize_limit (hs.monotone h) hv

/-- Existential witnesses for the full domain can be moved into the
next stage after all arguments have appeared. -/
theorem reflect_limit (mono : Monotone s) (hs : ∀ i, Ready M (s i) (s (i+1)) φ)
    (sub : ∀ i, ∀ z ∈ s i, z ∈ M) :
    ∀ v : Env n, (∀ i, v i ∈ limit s) →
      (φ.sat {x | x ∈ limit s} v ↔ φ.sat M v) := by
  induction φ with
  | eq | mem => exact fun _ _ => Iff.rfl
  | neg a ih => exact fun v hv => not_congr (ih hs v hv)
  | and a b ih jh =>
    exact fun v hv => and_congr (ih (fun i => (hs i).1) v hv)
      (jh (fun i => (hs i).2) v hv)
  | ex a ih =>
    intro v hv
    have he (x : V) (hx : x ∈ limit s) :=
      ih (fun i => (hs i).1) (Fin.cons x v)
        (Definable.cons_mem (M := {x | x ∈ limit s}) hx hv)
    simp only [Formula.sat]
    constructor
    · rintro ⟨x,hx,hx'⟩
      obtain ⟨i,hi⟩ := mem_limit.mp hx
      exact ⟨x,sub i x hi,(he x hx).mp hx'⟩
    · intro hx
      obtain ⟨k,hk⟩ := localize_limit mono hv
      obtain ⟨x,hu,hx'⟩ := (hs k).2 v hk hx
      have hm := mem_limit.mpr ⟨k+1,hu⟩
      exact ⟨x,hm,(he x hm).mpr hx'⟩

theorem Chain.reflect (hs : Chain M φ s) (h : TransitiveZF M) :
    ∀ v : Env n, (∀ i, v i ∈ limit s) →
      (φ.sat {x | x ∈ limit s} v ↔ φ.sat M v) :=
  reflect_limit (hs.monotone h) (fun i => (hs.2 i).2)
    (fun i _ hi => h.transitive ((hs.1 i).mem h) hi)

end Reflection

theorem reflect_formula (h : TransitiveZF M) (φ : Formula n) {A : V} (ha : A ∈ M) :
    ∃ W ∈ M, A ∈ W ∧ (∀ v : Env n, (∀ i, v i ∈ W) →
      (φ.sat {x | x ∈ W} v ↔ φ.sat M v)) ∧
      ∃ L, Hierarchy.Layer M L ∧ W = ZFSet.sUnion L := by
  obtain ⟨s,hr,hm,hs⟩ := Reflection.chain_exists h φ ha
  exact ⟨Reflection.limit s,h.unions _ hr,Reflection.mem_limit.mpr ⟨0,hm⟩,
    hs.reflect h,hs.layer h hr⟩

end Idempotent_Ultrafilters.Universe
