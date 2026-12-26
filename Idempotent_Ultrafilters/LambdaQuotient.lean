module

public import Idempotent_Ultrafilters.LambdaSatisfaction

/-! # The equality quotient of coherent terms

Each stage proves congruence in both arguments of application. Intersecting
the two eventual sets of stages transports this fact to the limit.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

open Filter

variable {rules : ArithmeticRules}

variable {σ τ : Ty}

def Thread.app {A : Tower} (f : Thread A (σ ⇒ₜ τ)) (x : Thread A σ) : Thread A τ where
  val n := (f.val n).app (x.val n)
  stable := by
    filter_upwards [f.stable,x.stable] with n hf hx
    rw [Term.subst,hf,hx]

def Equivalent (C : Chain rules) {σ : Ty} (a b : Thread C.tower σ) :=
  ∀ᶠ n in atTop, C.At n (Equal σ (a.val n) (b.val n))

namespace Equivalent

variable {C : Chain rules} {x y z : Thread C.tower σ} {f g : Thread C.tower (σ ⇒ₜ τ)}

theorem refl (a : Thread C.tower σ) : Equivalent C a a :=
  Eventually.of_forall fun _ => Proof.refl _

theorem symm (e : Equivalent C x y) : Equivalent C y x :=
  e.mono fun _ h => Proof.extSym h

theorem trans (e : Equivalent C x y) (d : Equivalent C y z) : Equivalent C x z :=
  (e.and d).mono fun _ h => Proof.extTrans h.1 h.2

theorem app (ef : Equivalent C f g) (ex : Equivalent C x y) :
    Equivalent C (f.app x) (g.app y) := by
  filter_upwards [ef,ex] with n hf hx
  exact (Proof.fn hf (x.val n)).extTrans (Proof.extArg hx (g.val n))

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
  ⟨Quotient.exact,fun e => @Quotient.sound _ (elemSetoid C σ) x y e⟩

theorem embed_surjective (σ : Ty) : Function.Surjective (@embed rules C σ) :=
  Quotient.mk_surjective

def apply (C : Chain rules) {σ τ : Ty} (f : Elem C (σ ⇒ₜ τ)) (x : Elem C σ) : Elem C τ :=
  Quotient.lift₂ (fun a b => embed C (Thread.app a b))
    (fun _ _ _ _ hf hx => (embed_eq C).mpr (Equivalent.app hf hx)) f x

@[simp] theorem apply_embed (f : Thread C.tower (σ ⇒ₜ τ)) (x : Thread C.tower σ) :
    apply C (embed C f) (embed C x) = embed C (f.app x) := rfl

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
