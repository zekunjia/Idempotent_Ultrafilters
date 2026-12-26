module

public import Idempotent_Ultrafilters.Extension

/-!
# Countable catalogues without countably branching representatives

When a name has many copies of the same edge, the decision requirement
for the entire connective occurs once. All remaining requirements come
from the assertions at its edges. These assertions depend only on the
condition and the subname, so that countability of the set of such pairs
is enough. No representative is replaced and no forcing relation is changed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.ForcingName

open Set Assertion Formula

universe u v

variable {P : Type u} [Preorder P] {D : Set (Name P)} {I : Type v}

namespace Assertion

/-- Count the distinct assertions, not the indices used to present them. -/
theorem small_noneOf_range {B : I → Assertion P} (hr : (range B).Countable)
    (h : ∀ i, (B i).Small) : (noneOf B).Small := by
  have hu : (⋃ A ∈ range B, A.demands).Countable := by
    apply hr.biUnion
    rintro _ ⟨i,rfl⟩
    exact h i
  have hs : (⋃ i, (B i).demands) ⊆ ⋃ A ∈ range B, A.demands := by
    intro R hR
    obtain ⟨i,hi⟩ := mem_iUnion.mp hR
    exact mem_biUnion (mem_range_self i) hi
  exact (hu.mono hs).insert _

variable [Countable P]

theorem tagged_range (hd : D.Countable) (p : I → P) (x : I → Name P)
    (hx : ∀ i, x i ∈ D) (B : P → Name P → Assertion P) :
    (range (fun i => B (p i) (x i))).Countable := by
  refine (((countable_univ (α := P)).prod hd).image (Function.uncurry B)).mono ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨(p i,x i),⟨mem_univ _,hx i⟩,rfl⟩

theorem small_tagged_any (hd : D.Countable) (p : I → P) (x : I → Name P)
    (hx : ∀ i, x i ∈ D) (B : P → Name P → Assertion P)
    (h : ∀ i, (B (p i) (x i)).Small) :
    (Assertion.any fun i => B (p i) (x i)).Small :=
  (small_noneOf_range (tagged_range hd p x hx B) h).neg

theorem small_tagged_all (hd : D.Countable) (p : I → P) (x : I → Name P)
    (hx : ∀ i, x i ∈ D) (B : P → Name P → Assertion P)
    (h : ∀ i, (B (p i) (x i)).Small) :
    (Assertion.all fun i => B (p i) (x i)).Small :=
  small_noneOf_range (tagged_range hd p x hx (fun a b => (B a b).neg)) fun i => (h i).neg

end Assertion

variable [Countable P]

theorem Hereditary.equality_small (hc : Hereditary D) (hd : D.Countable)
    {x y : Name P} (hx : x ∈ D) (hy : y ∈ D) : (x.equality y).Small := by
  induction x generalizing y with
  | mk I p f ih =>
    cases y with
    | mk J q g =>
      have hf : ∀ i, f i ∈ D := hc _ hx
      have hg : ∀ j, g j ∈ D := hc _ hy
      rw [Name.equality]
      apply Small.both
      · apply small_tagged_all hd p f hf (fun a x => (gate a).imp
          (Assertion.any fun j => (gate (q j)).both (x.equality (g j))))
        intro i
        apply (small_gate _).imp
        exact small_tagged_any hd q g hg
          (fun b y => (gate b).both ((f i).equality y))
          (fun j => (small_gate _).both (ih i (hf i) (hg j)))
      · apply small_tagged_all hd q g hg (fun b y => (gate b).imp
          (Assertion.any fun i => (gate (p i)).both ((f i).equality y)))
        intro j
        apply (small_gate _).imp
        exact small_tagged_any hd p f hf
          (fun a x => (gate a).both (x.equality (g j)))
          (fun i => (small_gate _).both (ih i (hf i) (hg j)))

theorem Hereditary.membership_small (hc : Hereditary D) (hd : D.Countable)
    {x y : Name P} (hx : x ∈ D) (hy : y ∈ D) : (x.membership y).Small :=
  small_tagged_any hd y.label y.sub (hc y hy) (fun b z => (gate b).both (x.equality z))
    (fun i => (small_gate _).both (hc.equality_small hd hx (hc y hy i)))

theorem Hereditary.compile_small (hc : Hereditary D) (hd : D.Countable)
    {n : ℕ} (φ : Formula n) {e : Fin n → Name P} (he : ∀ i, e i ∈ D) :
    (φ.compile D e).Small := by
  induction φ with
  | eq i j => exact hc.equality_small hd (he i) (he j)
  | mem i j => exact hc.membership_small hd (he i) (he j)
  | neg _ ih => exact (ih he).neg
  | and _ _ ih jh => exact (ih he).both (jh he)
  | ex _ ih =>
    rw [compile]
    have : Countable D := hd.to_subtype
    apply small_any
    intro x
    apply ih
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa using he i

/-- Arbitrarily large index types are allowed, provided that the
subnames all belong to the countable domain. -/
theorem catalogue_countable_of_hereditary (hd : D.Countable) (hc : Hereditary D) :
    (catalogue D).Countable := by
  have : Countable D := hd.to_subtype
  exact countable_iUnion fun _ => countable_iUnion fun φ =>
    countable_iUnion fun v => hc.compile_small hd φ fun i => (v i).property

theorem ClosedNames.exists_extension_of_countable (h : ClosedNames D)
    (hd : D.Countable) (p : P) :
    ∃ G, IsFilter G ∧ p ∈ G ∧ Meets G (catalogue D) ∧
      (model D G).Countable ∧ TransitiveZF (model D G) := by
  obtain ⟨G,hg,hp,hm⟩ :=
    exists_filter p (catalogue_countable_of_hereditary hd h.hereditary) catalogue_dense
  exact ⟨G,hg,hp,hm,hd.image _,h.extension hg hm⟩

end Idempotent_Ultrafilters.ForcingName
