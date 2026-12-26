module

public import Idempotent_Ultrafilters.CountCollapseInternal
public import Idempotent_Ultrafilters.CutSmall

/-!
# An internal transitive collapse of a membership substructure

The original set need not be transitive. Separation by elements of the
substructure is used only for injectivity and transport of formulas.
Smallness, transitivity of the image, and preservation of real parameters
require no such assumption.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.CountCollapse

open ForcingName Constructible

variable {M : Set V} {B z : V}

theorem image_iff : z ∈ π B B ↔ ∃ x ∈ B, π B x = z := by
  rw [π,mem_collapse]
  exact ⟨fun ⟨x,hx,_,e⟩ => ⟨x,hx,e⟩,fun ⟨x,hx,e⟩ => ⟨x,hx,hx,e⟩⟩

theorem transitive (B : V) : (π B B).IsTransitive := by
  intro x hx y hy
  obtain ⟨a,_,rfl⟩ := image_iff.mp hx
  obtain ⟨b,hb,_,e⟩ := mem_collapse.mp hy
  exact image_iff.mpr ⟨b,hb,e⟩

/-- The isomorphism as a relation isomorphism on the two actual domains. -/
noncomputable def iso (hs : Separating {z | z ∈ B}) :
    RelIso (fun x y : B => x.val ∈ y.val)
      (fun x y : π B B => x.val ∈ y.val) := by
  let f : B → π B B := fun x => ⟨π B x.val,image_iff.mpr ⟨x.val,x.property,rfl⟩⟩
  refine RelIso.ofBijective f ⟨?_,?_⟩ (fun x _ => collapse_mem hs x.property)
  · intro x y e
    exact Subtype.ext (collapse_inj hs x.property y.property (congrArg Subtype.val e))
  · intro y
    obtain ⟨x,hx,e⟩ := image_iff.mp y.property
    exact ⟨⟨x,hx⟩,Subtype.ext e⟩

@[simp] theorem iso_apply (hs : Separating {z | z ∈ B}) (x : B) :
    (iso hs x).val = π B x.val := rfl

/-- All first-order formulas are preserved, with the assignment
transported coordinate by coordinate. -/
theorem sat (hs : Separating {z | z ∈ B}) {n : ℕ} (φ : Formula n) {v : Env n}
    (hv : ∀ i, v i ∈ B) :
    φ.sat {z | z ∈ B} v ↔ φ.sat {z | z ∈ π B B} (π B ∘ v) := by
  induction φ with
  | eq i j =>
    exact ⟨fun e => congrArg (π B) e,fun e => collapse_inj hs (hv i) (hv j) e⟩
  | mem i j => exact (collapse_mem hs (hv i)).symm
  | neg _ ih => exact not_congr (ih hv)
  | and _ _ ih jh => exact and_congr (ih hv) (jh hv)
  | ex φ ih =>
    rw [Formula.sat,Formula.sat]
    have e (x : V) (hx : x ∈ B) := ih
      (Definable.cons_mem (M := {z | z ∈ B}) (v := v) (x := x) hx hv)
    simp only [Fin.comp_cons] at e
    constructor
    · rintro ⟨x,hx,p⟩
      exact ⟨_,image_iff.mpr ⟨x,hx,rfl⟩,(e x hx).mp p⟩
    · rintro ⟨y,hy,p⟩
      obtain ⟨x,hx,rfl⟩ := image_iff.mp hy
      exact ⟨x,hx,(e x hx).mpr p⟩

/-- The collapse fixes each real parameter when the domain contains ω
pointwise, even if it does not contain ω as an element. -/
theorem real_mem (hn : ∀ n, nat n ∈ B) {X : Set ℕ} (hx : real X ∈ B) :
    real X ∈ π B B :=
  image_iff.mpr ⟨_,hx,collapse_real (S := {z | z ∈ B}) hn X⟩

theorem small (h : TransitiveZF M) (mb : B ∈ M) (sb : SmallSet M B) :
    SmallSet M (π B B) := by
  obtain ⟨g,mg,fg,hit⟩ := Endomap.graph (internal h mb) h mb
  apply SmallSet.of_cover h sb mg fg
  intro z hz
  obtain ⟨x,hx,rfl⟩ := image_iff.mp hz
  exact ⟨x,hx,hit x hx⟩

end Idempotent_Ultrafilters.Universe.CountCollapse
