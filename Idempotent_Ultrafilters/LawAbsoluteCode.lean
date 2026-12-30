module

public import Idempotent_Ultrafilters.LawCubeLimit

/-! # Countably supported event codes on a binary cube

Leaves store truth tables on finite sets of coordinates. Complement
and countable union are interpreted on the sample space at hand, so
a single code can be read on two entirely different sample spaces.
For an arbitrary index type these codes present the product σ-algebra;
for a countable index type this is the full Borel σ-algebra.
-/

@[expose] public section

open Set MeasureTheory

namespace Idempotent_Ultrafilters.Law.Cube

universe u

inductive Event (I : Type u) : Type u where
  | table (J : Finset I) (A : Set (J → Bool))
  | neg (c : Event I)
  | union (p : ℕ → Event I)

namespace Event

variable {I : Type*} {Ω : Type*}

def read (X : Ω → I → Bool) : Event I → Set Ω
  | .table J A => {x | J.restrict (X x) ∈ A}
  | .neg c => (read X c)ᶜ
  | .union p => ⋃ i, read X (p i)

def body (c : Event I) := c.read id

def support : Event I → Set I
  | .table J _ => ↑J
  | .neg c => c.support
  | .union p => ⋃ i, (p i).support

theorem countable_support (c : Event I) : c.support.Countable := by
  induction c with
  | table J _ => exact J.countable_toSet
  | neg _ ih => exact ih
  | union _ ih => exact countable_iUnion ih

theorem determined (c : Event I) {x y : I → Bool} (h : EqOn x y c.support) :
    x ∈ c.body ↔ y ∈ c.body := by
  unfold body
  induction c with
  | table J A =>
    have e : J.restrict x = J.restrict y := funext fun i => h i.property
    exact iff_of_eq (congrArg (· ∈ A) e)
  | neg _ ih => exact not_congr (ih h)
  | union p ih =>
    simp only [read,mem_iUnion]
    exact exists_congr fun i => ih i (h.mono (subset_iUnion (fun j => (p j).support) i))

theorem preimage (c : Event I) (X : Ω → I → Bool) : X ⁻¹' c.body = c.read X := by
  unfold body
  induction c with
  | table => rfl
  | neg _ ih => rw [read,read,preimage_compl,ih]
  | union _ ih => simp only [read,preimage_iUnion,ih]

theorem measurable (c : Event I) : MeasurableSet c.body := by
  unfold body
  induction c with
  | table J A =>
    exact MeasurableSet.cylinder (s := J) ((Set.to_countable A).measurableSet)
  | neg _ ih => exact ih.compl
  | union _ ih => exact MeasurableSet.iUnion ih

theorem exists_code {A : Set (I → Bool)} (h : MeasurableSet A) :
    ∃ c : Event I, c.body = A := by
  have g : MeasurableSpace.GenerateMeasurable (measurableCylinders (fun _ : I => Bool)) A := by
    change @MeasurableSet _ (MeasurableSpace.generateFrom _) A
    rwa [generateFrom_measurableCylinders]
  clear h
  induction g with
  | basic U hu =>
    obtain ⟨J,B,_,rfl⟩ := (mem_measurableCylinders _).mp hu
    exact ⟨.table J B,rfl⟩
  | empty => exact ⟨.table ∅ ∅,rfl⟩
  | compl U _ ih =>
    obtain ⟨c,rfl⟩ := ih
    exact ⟨.neg c,rfl⟩
  | iUnion f _ ih =>
    choose p hp using ih
    exact ⟨.union p,congrArg (fun F : ℕ → Set (I → Bool) => ⋃ i, F i) (funext hp)⟩

theorem borel_iff [Countable I] (A : Set (I → Bool)) :
    @MeasurableSet _ (borel _) A ↔ ∃ c : Event I, c.body = A := by
  rw [← BorelSpace.measurable_eq]
  exact ⟨exists_code,fun ⟨c,e⟩ => e ▸ c.measurable⟩

end Event

end Idempotent_Ultrafilters.Law.Cube
