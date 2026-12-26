module

public import Idempotent_Ultrafilters.FcSatisfaction

/-! # Provable equality and application in combinator chains -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

variable {rules : ArithmeticRules}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open Filter Ty

variable {k : ℕ}

def Thread.app {A : Tower} (k : ℕ) (σ : Ty)
    (f : Thread A (arr k σ)) (x : Thread A (low k)) : Thread A σ where
  val n := Term.app k σ (f.val n) (x.val n)
  stable := by
    filter_upwards [f.stable,x.stable] with n hf hx
    rw [Term.subst,hf,hx]

def Equivalent (C : Chain rules) {σ : Ty} (a b : Thread C.tower σ) :=
  ∀ᶠ n in atTop, C.At n (Form.eq (a.val n) (b.val n))

namespace Equivalent

variable {C : Chain rules} {x y z : Thread C.tower σ}

theorem refl (a : Thread C.tower σ) : Equivalent C a a :=
  Eventually.of_forall fun _ => Proof.refl _

theorem symm (h : Equivalent C x y) : Equivalent C y x :=
  h.mono fun _ d => Proof.sym d

theorem trans (h : Equivalent C x y) (d : Equivalent C y z) : Equivalent C x z :=
  (h.and d).mono fun _ g => Proof.trans g.1 g.2

theorem app (k : ℕ) (σ : Ty) {f g : Thread C.tower (arr k σ)} {x y : Thread C.tower (low k)}
    (hf : Equivalent C f g) (hx : Equivalent C x y) :
    Equivalent C (Thread.app k σ f x) (Thread.app k σ g y) := by
  filter_upwards [hf,hx] with n a b
  exact (Proof.fn a (x.val n)).trans (Proof.arg b (g.val n))

end Equivalent

variable (C : Chain rules)

def elemSetoid (C : Chain rules) (σ : Ty) : Setoid (Thread C.tower σ) where
  r := Equivalent C
  iseqv := ⟨Equivalent.refl,Equivalent.symm,Equivalent.trans⟩

abbrev Elem (C : Chain rules) (σ : Ty) := Quotient (elemSetoid C σ)

def embed (C : Chain rules) {σ : Ty} (x : Thread C.tower σ) : Elem C σ :=
  Quotient.mk (elemSetoid C σ) x

theorem embed_eq {x y : Thread C.tower σ} :
    embed C x = embed C y ↔ Equivalent C x y :=
  ⟨Quotient.exact,fun p => @Quotient.sound _ (elemSetoid C σ) x y p⟩

theorem embed_surjective (σ : Ty) : Function.Surjective (@embed _ C σ) :=
  Quotient.mk_surjective

def apply (C : Chain rules) (k : ℕ) (σ : Ty) (f : Elem C (arr k σ)) (x : Elem C (low k)) : Elem C σ :=
  Quotient.lift₂ (fun a b => embed C (Thread.app k σ a b))
    (fun _ _ _ _ hf hx => (embed_eq C).mpr (Equivalent.app k σ hf hx)) f x

@[simp] theorem apply_embed (f : Thread C.tower (arr k σ)) (x : Thread C.tower (low k)) :
    apply C k σ (embed C f) (embed C x) = embed C (Thread.app k σ f x) := rfl

end Idempotent_Ultrafilters.Higher.Fc.Henkin
