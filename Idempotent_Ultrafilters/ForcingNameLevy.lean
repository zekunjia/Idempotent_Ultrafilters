module

public import Idempotent_Ultrafilters.ForcingNameAction
public import Idempotent_Ultrafilters.LevySymmetry

/-! # Homogeneity and localization in the finite-condition collapse -/

@[expose] public section

namespace Idempotent_Ultrafilters.Levy

open Set ForcingName

universe u

variable {κ : Type u} [LinearOrder κ] {D : Set (Name (Cond κ))} {n : ℕ}

/-- The domain need only be closed under finite-support reindexings. -/
def SymmetricDomain (D : Set (Name (Cond κ))) :=
  ∀ f, FiniteSupport f → Invariant (reindex f) D

theorem SymmetricDomain.homogeneous (hd : SymmetricDomain D) (p q : Cond κ) :
    ∃ σ : Cond κ ≃o Cond κ, Invariant σ D ∧ ∃ r, r ≤ σ p ∧ r ≤ q := by
  obtain ⟨f,hf,h⟩ := finite_homogeneous p q
  exact ⟨reindex f,hd f hf,h⟩

/-- A first-order assertion with only ground parameters is either
forced by every condition or forced by none. -/
theorem check_forcing_constant (hd : SymmetricDomain D) (φ : Formula n)
    (a : Fin n → ZFSet.{u}) (p q : Cond κ) :
    (φ.compile D (Name.check ∘ a)).forces p ↔ (φ.compile D (Name.check ∘ a)).forces q :=
  ⟨fun hf => φ.homogeneous hd.homogeneous a hf q,
    fun hf => φ.homogeneous hd.homogeneous a hf p⟩

theorem check_agreement (hd : SymmetricDomain D) (φ : Formula n)
    (a : Fin n → ZFSet.{u}) {G H : Set (Cond κ)}
    (hg : ForcingName.IsFilter G) (hi : ForcingName.IsFilter H)
    (gm : ForcingName.Meets G (φ.compile D (Name.check ∘ a)).demands)
    (hm : ForcingName.Meets H (φ.compile D (Name.check ∘ a)).demands) :
    φ.sat (Formula.model D G) a ↔ φ.sat (Formula.model D H) a :=
  φ.generic_agreement hd.homogeneous a hg hi gm hm

/-- Invariance under all tail reindexings, allowing harmless reindexing
of the branches of a name. -/
def Supported (β : κ) (x : Name (Cond κ)) :=
  ∀ f, FiniteSupport f → (∀ ξ < β, f ξ = Equiv.refl _) → Name.Moves (reindex f) x x

theorem supported_check (β : κ) (a : ZFSet.{u}) : Supported β (Name.check a) :=
  fun _ _ _ => Name.moves_check _ a

/-- Literal support in the initial segment is sufficient. -/
def Based (β : κ) : Name (Cond κ) → Prop
  | ⟨_,a,f⟩ => ∀ i, Below β (a i) ∧ Based β (f i)

theorem Based.supported {β : κ} {x : Name (Cond κ)} (h : Based β x) :
    Supported β x := by
  intro g hg hfix
  induction x with
  | mk I a f ih =>
    rw [Based] at h
    exact Name.Moves.node (Equiv.refl I) (fun i => fixed_below hfix (h i).1)
      (fun i => ih i (h i).2)

variable {β : κ} {v : Fin n → Name (Cond κ)}

/-- For parameters supported below a cut, deleting the tail of a forcing
condition does not change the truth value it forces. -/
theorem forcing_lower (hd : SymmetricDomain D) (φ : Formula n)
    (hv : ∀ i, Supported β (v i)) (p : Cond κ) :
    (φ.compile D v).forces p ↔ (φ.compile D v).forces (lower β p) := by
  refine ⟨?_,(φ.compile D v).stronger (le_lower p β)⟩
  intro h
  apply Assertion.regular
  intro q hq
  obtain ⟨f,hf,hfix,r,hr,hrq⟩ := move_outside p q (Iio β)
    (fun _ _ _ _ e a b => q.single (hq ⟨a,e⟩) b)
  have hs := φ.symmetry (hd f hf) (fun i => hv i f hf hfix)
  exact ⟨r,hrq,(φ.compile D v).stronger hr ((hs p).mp h)⟩

/-- A truth calculation with supported parameters depends only on the
projected filter, even for formulas with unbounded quantifiers. -/
theorem truth_lower (hd : SymmetricDomain D) (φ : Formula n)
    (hv : ∀ i, Supported β (v i)) {G : Set (Cond κ)} (hg : ForcingName.IsFilter G)
    (gm : ForcingName.Meets G (φ.compile D v).demands) :
    φ.sat (Formula.model D G) (Formula.eval G v) ↔
      ∃ p ∈ lower β '' G, (φ.compile D v).forces p := by
  rw [Formula.truth hg gm]
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨_,mem_image_of_mem _ hp,(forcing_lower hd φ hv p).mp h⟩
  · rintro ⟨_,⟨p,hp,rfl⟩,h⟩
    exact ⟨p,hp,(forcing_lower hd φ hv p).mpr h⟩

end Idempotent_Ultrafilters.Levy
