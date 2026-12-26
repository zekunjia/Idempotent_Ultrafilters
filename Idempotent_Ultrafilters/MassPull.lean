module

public import Idempotent_Ultrafilters.MassShift
public import Idempotent_Ultrafilters.MassPush

/-! # Internal inverse images and charge-preserving changes of variables -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName

variable {M : Set V} {X Y A : V} {f : V → V}

/-- Inverse images are taken relative to the source set, with no
assumptions on the map outside it. -/
noncomputable def inverse (X : V) (f : V → V) (A : V) : V :=
  ZFSet.sep (fun x => f x ∈ A) X

@[simp] theorem mem_inverse {x : V} : x ∈ inverse X f A ↔ x ∈ X ∧ f x ∈ A :=
  ZFSet.mem_sep

theorem push_eq (X : V) (w : V → ℝ) (f : V → V) (A : V) :
    push X w f A = w (inverse X f A) := rfl

theorem inverse_term (h : TransitiveZF M) {k : ℕ} {x a : Env k → V}
    (hx : Term M x) (hf : Endomap M f) (ha : Term M a) :
    Term M fun v => inverse (x v) f (a v) :=
  hx.comprehend h (fun v z => f z ∈ a v) ((hf (first M k)).mem ha.weaken)

theorem inverse_internal (h : TransitiveZF M) (mx : X ∈ M) (hf : Endomap M f) :
    Endomap M (inverse X f) := fun ha => inverse_term h (Term.param mx) hf ha

theorem inverse_diff (X : V) (f : V → V) (A B : V) :
    inverse X f (A \ B) = inverse X f A \ inverse X f B := by
  ext z
  simp only [mem_inverse,ZFSet.mem_sdiff]
  tauto

theorem inverse_union (X : V) (f : V → V) (A B : V) :
    inverse X f (A ∪ B) = inverse X f A ∪ inverse X f B := by
  ext z
  simp only [mem_inverse,ZFSet.mem_union,and_or_left]

theorem inverse_inter (X : V) (f : V → V) (A B : V) :
    inverse X f (A ∩ B) = inverse X f A ∩ inverse X f B := by
  ext z
  simp only [mem_inverse,ZFSet.mem_inter]
  tauto

theorem inverse_comp (into : ∀ x ∈ X, f x ∈ Y) (g : V → V) (A : V) :
    inverse X f (inverse Y g A) = inverse X (g ∘ f) A := by
  ext z
  simp only [mem_inverse,Function.comp_apply]
  exact and_congr_right fun hz => and_iff_right (into z hz)

theorem inverse_twice (into : ∀ x ∈ X, f x ∈ X) (inv : ∀ x ∈ X, f (f x) = x)
    (sub : A ⊆ X) : inverse X f (inverse X f A) = A := by
  rw [inverse_comp into]
  ext z
  rw [mem_inverse,Function.comp_apply]
  constructor
  · rintro ⟨hz,e⟩
    rwa [inv z hz] at e
  · exact fun hz => ⟨sub hz,by rwa [inv z (sub hz)]⟩

/-- A change of variables gives a shift if it preserves the generating
algebra and the charge there. No measurability of external sets is needed. -/
noncomputable def Space.pullShift (d : Space M) (hf : Endomap M f)
    (into : ∀ x ∈ d.X, f x ∈ d.X) (inv : ∀ x ∈ d.X, f (f x) = x)
    (stable : ∀ A ∈ d.C, inverse d.X f A ∈ d.C)
    (preserve : ∀ A ∈ d.C, d.w (inverse d.X f A) = d.w A) : d.Shift where
  pull := inverse d.X f
  term := inverse_internal d.model d.alg.space hf
  stable := stable
  inv A ha := inverse_twice into inv (d.alg.sub A ha)
  diff A _ B _ := inverse_diff d.X f A B
  preserve := preserve

end Idempotent_Ultrafilters.Universe.Mass
