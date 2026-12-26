module

public import Idempotent_Ultrafilters.LambdaBarePrefix

/-! # Uniformly represented dense sets of binary prefixes -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

noncomputable section

variable {C : Chain .recursion}

variable [C.Selects]

namespace Chain

variable (C)

def Upward (D : C.Num → Prop) := ∀ ⦃p q⦄, D p → C.Grows p q → D q

def Dense (D : C.Num → Prop) := ∀ p, ∃ q, C.Grows p q ∧ D q

def Meets (D : C.Num → C.Num → Prop) (x : Elem C R) :=
  ∀ i, ∃ p, C.Fits p x ∧ D i p

structure Requirements (D : C.Num → C.Num → Prop) : Prop where
  test : ∀ {Γ} {i p : Args C Γ → C.Num}, Poly C Γ i → Poly C Γ p →
    Checkable C Γ (fun v => D (i v) (p v))
  up : ∀ i, C.Upward (D i)
  dense : ∀ i, C.Dense (D i)

variable {C} {D E : C.Num → Prop}

theorem Dense.inter (d : C.Dense D) (u : C.Upward D) (e : C.Dense E) :
    C.Dense fun p => D p ∧ E p := by
  intro p
  obtain ⟨q,h,a⟩ := d p
  obtain ⟨r,g,b⟩ := e q
  exact ⟨r,h.trans g,u a g,b⟩

variable {A B : C.Num → C.Num → Prop}

theorem Requirements.inter (d : C.Requirements A) (e : C.Requirements B) :
    C.Requirements fun i p => A i p ∧ B i p where
  test i p := (d.test i p).and (e.test i p)
  up i _ _ h g := ⟨d.up i h.1 g,e.up i h.2 g⟩
  dense i := (d.dense i).inter (d.up i) (e.dense i)

theorem meets_inter {x : Elem C R} (h : C.Meets (fun i p => A i p ∧ B i p) x) :
    C.Meets A x ∧ C.Meets B x :=
  ⟨fun i => (h i).imp fun _ a => ⟨a.1,a.2.1⟩,fun i => (h i).imp fun _ a => ⟨a.1,a.2.2⟩⟩

end Chain

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
